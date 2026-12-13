<#
.SYNOPSIS
Parallel sharded Lean 4.36.0 certificate verifier for limb census outputs.

.DESCRIPTION
Streams certs (`T`/`C`/`N`), confluence links, and divergence routes (`H`/`R`) via an
inline compiled C# streaming chunker across parallel `limb_verify.exe` worker processes,
validating strict global ascending LID order (`prev < lid < Limit`) and exact line counts
while piping chunks directly over stdin with < 1s script overhead.
#>
[CmdletBinding()]
param(
    [string]$CertFile,
    [string]$LinksFile,
    [string]$RoutesFile,
    [Parameter(Mandatory = $true)]
    [long]$Limit,
    [int]$ChunkLines = 200000,
    [int]$Workers = 8,
    [string]$Verifier = "target\lean\limb_verify.exe"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

if ($Limit -le 0) {
    throw "Limit must be positive (got $Limit)."
}
if ($ChunkLines -le 0) {
    throw "ChunkLines must be positive (got $ChunkLines)."
}
if ($Workers -le 0) {
    throw "Workers must be positive (got $Workers)."
}
if ([string]::IsNullOrWhiteSpace($CertFile) -and [string]::IsNullOrWhiteSpace($LinksFile) -and [string]::IsNullOrWhiteSpace($RoutesFile)) {
    throw "Specify at least one of -CertFile, -LinksFile, or -RoutesFile."
}

$verifierPath = (Resolve-Path -LiteralPath $Verifier).Path

$csharpCode = @'
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

public static class LimbParallelVerifier
{
    private sealed class ChunkJob
    {
        public int Index;
        public int Count;
        public byte[] Header;
        public byte[] Body;
        public string Mode;
        public string Args;
    }

    private sealed class ActiveRegistry
    {
        private readonly object _lock = new object();
        private readonly List<Process> _procs = new List<Process>();

        public void Add(Process p)
        {
            lock (_lock) { _procs.Add(p); }
        }

        public void Remove(Process p)
        {
            lock (_lock) { _procs.Remove(p); }
        }

        public void KillAll()
        {
            lock (_lock)
            {
                for (int i = 0; i < _procs.Count; i++)
                {
                    try
                    {
                        if (!_procs[i].HasExited) _procs[i].Kill();
                    }
                    catch { }
                }
            }
        }
    }

    private static bool ParseAsciiLong(string s, int start, int len, out long val)
    {
        val = 0;
        if (len <= 0 || start < 0 || start + len > s.Length) return false;
        long acc = 0;
        for (int i = 0; i < len; i++)
        {
            char c = s[start + i];
            if (c < '0' || c > '9') return false;
            int d = c - '0';
            if (acc > (long.MaxValue - d) / 10) return false;
            acc = acc * 10 + d;
        }
        val = acc;
        return true;
    }

    private static void RunWorker(string exePath, ChunkJob job, ActiveRegistry reg, CancellationToken ct)
    {
        ct.ThrowIfCancellationRequested();
        ProcessStartInfo psi = new ProcessStartInfo();
        psi.FileName = exePath;
        psi.Arguments = job.Args;
        psi.UseShellExecute = false;
        psi.CreateNoWindow = true;
        psi.RedirectStandardInput = true;
        psi.RedirectStandardOutput = true;
        psi.RedirectStandardError = true;

        using (Process proc = new Process())
        {
            proc.StartInfo = psi;
            if (!proc.Start())
            {
                throw new InvalidOperationException(
                    string.Format("Failed to launch verifier for {0} chunk #{1}.", job.Mode, job.Index));
            }
            reg.Add(proc);
            try
            {
                Task<string> outTask = proc.StandardOutput.ReadToEndAsync();
                Task<string> errTask = proc.StandardError.ReadToEndAsync();
                try
                {
                    Stream stdin = proc.StandardInput.BaseStream;
                    if (job.Header != null && job.Header.Length > 0)
                    {
                        stdin.Write(job.Header, 0, job.Header.Length);
                    }
                    if (job.Body != null && job.Body.Length > 0)
                    {
                        stdin.Write(job.Body, 0, job.Body.Length);
                    }
                    stdin.Flush();
                    stdin.Close();
                }
                catch (IOException)
                {
                    // Child may exit early on a rejected certificate; read exit code and stderr below.
                }
                proc.WaitForExit();
                string stdout = outTask.GetAwaiter().GetResult().Trim();
                string stderr = errTask.GetAwaiter().GetResult().Trim();
                if (proc.ExitCode != 0)
                {
                    string detail = stderr.Length > 0 ? stderr
                        : (stdout.Length > 0 ? stdout : string.Format("exit code {0}", proc.ExitCode));
                    throw new InvalidOperationException(
                        string.Format("Lean verification failed for {0} chunk #{1} ({2} lines): {3}",
                            job.Mode, job.Index, job.Count, detail));
                }
            }
            finally
            {
                reg.Remove(proc);
            }
        }
    }

    private static string RunPipeline(
        string mode,
        string path,
        string exePath,
        long limit,
        int chunkLines,
        int workers)
    {
        Stopwatch sw = Stopwatch.StartNew();
        BlockingCollection<ChunkJob> queue = new BlockingCollection<ChunkJob>(Math.Max(2, workers * 2));
        ActiveRegistry reg = new ActiveRegistry();
        CancellationTokenSource cts = new CancellationTokenSource();
        Exception workerError = null;
        int errorFlag = 0;

        Task[] tasks = new Task[workers];
        for (int w = 0; w < workers; w++)
        {
            tasks[w] = Task.Run(() =>
            {
                try
                {
                    foreach (ChunkJob job in queue.GetConsumingEnumerable(cts.Token))
                    {
                        RunWorker(exePath, job, reg, cts.Token);
                    }
                }
                catch (OperationCanceledException)
                {
                }
                catch (Exception ex)
                {
                    if (Interlocked.Exchange(ref errorFlag, 1) == 0)
                    {
                        workerError = ex;
                        cts.Cancel();
                        reg.KillAll();
                    }
                }
            });
        }

        long total = 0;
        int chunkIdx = 0;
        Exception producerError = null;
        try
        {
            Encoding ascii = Encoding.ASCII;
            byte[] headerBytes = null;
            MemoryStream buf = new MemoryStream(Math.Min(chunkLines * 48, 32 * 1024 * 1024));
            int countInBuf = 0;

            Action flushChunk = () =>
            {
                if (countInBuf == 0) return;
                chunkIdx++;
                int cnt = countInBuf;
                byte[] body = buf.ToArray();
                buf.SetLength(0);
                countInBuf = 0;
                total += cnt;

                string args;
                if (mode == "certs")
                    args = string.Format("certs - {0} {1}", limit, cnt);
                else if (mode == "links")
                    args = string.Format("links - {0} {1}", cnt, limit);
                else
                    args = string.Format("routes - {0} {1}", limit, cnt);

                ChunkJob job = new ChunkJob
                {
                    Index = chunkIdx,
                    Count = cnt,
                    Header = headerBytes,
                    Body = body,
                    Mode = mode,
                    Args = args
                };
                queue.Add(job, cts.Token);
            };

            using (FileStream fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read, 1 << 20, FileOptions.SequentialScan))
            using (StreamReader reader = new StreamReader(fs, ascii, false, 1 << 20))
            {
                if (mode == "certs")
                {
                    MemoryStream hdr = new MemoryStream(65536);
                    string line;
                    string firstCert = null;
                    while ((line = reader.ReadLine()) != null)
                    {
                        if (line.Length == 0) continue;
                        if (line.Length >= 2 && line[0] == 'T' && line[1] == ' ')
                        {
                            byte[] b = ascii.GetBytes(line);
                            hdr.Write(b, 0, b.Length);
                            hdr.WriteByte((byte)'\n');
                        }
                        else
                        {
                            firstCert = line;
                            break;
                        }
                    }
                    headerBytes = hdr.ToArray();
                    long prev = -1;
                    string cur = firstCert;
                    while (cur != null)
                    {
                        if (cur.Length > 0)
                        {
                            if (cur.Length < 4 || (cur[0] != 'C' && cur[0] != 'N') || cur[1] != ' ')
                                throw new InvalidOperationException("Unexpected cert tag (expected C or N): " + cur);
                            int sp2 = cur.IndexOf(' ', 2);
                            if (sp2 < 0)
                                throw new InvalidOperationException("Malformed cert LID: " + cur);
                            long lid;
                            if (!ParseAsciiLong(cur, 2, sp2 - 2, out lid))
                                throw new InvalidOperationException("Invalid cert LID: " + cur);
                            if (lid <= prev || lid >= limit)
                                throw new InvalidOperationException(
                                    string.Format("Out-of-order or out-of-range cert LID {0} (prev={1}, limit={2})", lid, prev, limit));
                            prev = lid;
                            byte[] b = ascii.GetBytes(cur);
                            buf.Write(b, 0, b.Length);
                            buf.WriteByte((byte)'\n');
                            countInBuf++;
                            if (countInBuf >= chunkLines) flushChunk();
                        }
                        cur = reader.ReadLine();
                    }
                }
                else if (mode == "links")
                {
                    string line;
                    while ((line = reader.ReadLine()) != null)
                    {
                        if (line.Length == 0) continue;
                        int sp1 = line.IndexOf(' ');
                        if (sp1 <= 0) throw new InvalidOperationException("Malformed link line: " + line);
                        int sp2 = line.IndexOf(' ', sp1 + 1);
                        if (sp2 <= sp1 + 1) throw new InvalidOperationException("Malformed link line: " + line);
                        int sp3 = line.IndexOf(' ', sp2 + 1);
                        if (sp3 <= sp2 + 1 || line.IndexOf(' ', sp3 + 1) >= 0)
                            throw new InvalidOperationException("Malformed link line: " + line);
                        long src, dst;
                        if (!ParseAsciiLong(line, 0, sp1, out src) || !ParseAsciiLong(line, sp1 + 1, sp2 - sp1 - 1, out dst))
                            throw new InvalidOperationException("Malformed link line: " + line);
                        if (src < 0 || src >= limit || dst < 0 || dst >= limit || src == dst)
                            throw new InvalidOperationException(
                                string.Format("Out-of-range or self link: {0} (limit={1})", line, limit));
                        byte[] b = ascii.GetBytes(line);
                        buf.Write(b, 0, b.Length);
                        buf.WriteByte((byte)'\n');
                        countInBuf++;
                        if (countInBuf >= chunkLines) flushChunk();
                    }
                }
                else
                {
                    long prev = -1;
                    string line;
                    while ((line = reader.ReadLine()) != null)
                    {
                        if (line.Length == 0) continue;
                        if (line.Length < 4 || (line[0] != 'H' && line[0] != 'R') || line[1] != ' ')
                            throw new InvalidOperationException("Unexpected route tag (expected H or R): " + line);
                        int sp2 = line.IndexOf(' ', 2);
                        if (sp2 < 0)
                            throw new InvalidOperationException("Malformed route LID: " + line);
                        long lid;
                        if (!ParseAsciiLong(line, 2, sp2 - 2, out lid))
                            throw new InvalidOperationException("Invalid route LID: " + line);
                        if (lid <= prev || lid >= limit)
                            throw new InvalidOperationException(
                                string.Format("Out-of-order or out-of-range route LID {0} (prev={1}, limit={2})", lid, prev, limit));
                        prev = lid;
                        byte[] b = ascii.GetBytes(line);
                        buf.Write(b, 0, b.Length);
                        buf.WriteByte((byte)'\n');
                        countInBuf++;
                        if (countInBuf >= chunkLines) flushChunk();
                    }
                }
            }
            flushChunk();
        }
        catch (OperationCanceledException)
        {
        }
        catch (Exception ex)
        {
            producerError = ex;
            cts.Cancel();
            reg.KillAll();
        }
        finally
        {
            queue.CompleteAdding();
            try { Task.WaitAll(tasks); } catch { }
            reg.KillAll();
            cts.Dispose();
            queue.Dispose();
        }

        if (workerError != null) throw workerError;
        if (producerError != null) throw producerError;

        if (chunkIdx == 0)
        {
            return string.Format("Lean {0} verified: 0 entries in [0, {1}) ({2:F2}s)",
                mode, limit, sw.Elapsed.TotalSeconds);
        }
        return string.Format("Lean {0} verified: {1} entries across {2} chunks in [0, {3}) ({4:F2}s)",
            mode, total, chunkIdx, limit, sw.Elapsed.TotalSeconds);
    }

    public static string VerifyCerts(string path, string exePath, long limit, int chunkLines, int workers)
    {
        return RunPipeline("certs", path, exePath, limit, chunkLines, workers);
    }

    public static string VerifyLinks(string path, string exePath, long limit, int chunkLines, int workers)
    {
        return RunPipeline("links", path, exePath, limit, chunkLines, workers);
    }

    public static string VerifyRoutes(string path, string exePath, long limit, int chunkLines, int workers)
    {
        return RunPipeline("routes", path, exePath, limit, chunkLines, workers);
    }
}
'@

if (-not ("LimbParallelVerifier" -as [type])) {
    Add-Type -TypeDefinition $csharpCode -Language CSharp
}

if (-not [string]::IsNullOrWhiteSpace($CertFile)) {
    $resolved = (Resolve-Path -LiteralPath $CertFile).Path
    Write-Host ([LimbParallelVerifier]::VerifyCerts($resolved, $verifierPath, $Limit, $ChunkLines, $Workers))
}
if (-not [string]::IsNullOrWhiteSpace($LinksFile)) {
    $resolved = (Resolve-Path -LiteralPath $LinksFile).Path
    Write-Host ([LimbParallelVerifier]::VerifyLinks($resolved, $verifierPath, $Limit, $ChunkLines, $Workers))
}
if (-not [string]::IsNullOrWhiteSpace($RoutesFile)) {
    $resolved = (Resolve-Path -LiteralPath $RoutesFile).Path
    Write-Host ([LimbParallelVerifier]::VerifyRoutes($resolved, $verifierPath, $Limit, $ChunkLines, $Workers))
}
