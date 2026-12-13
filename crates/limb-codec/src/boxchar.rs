//! John Tromp's lambda diagrams (`boxchar`) rendered directly from preorder `&[Node]`.
//!
//! Supports `DiagramStyle::{Standard, Alt}` and `Charset::{Unicode, Ascii}` with
//! strict canvas-size guarding (`max_cells`) to prevent OOM on giant terms.
//! Pure Rust, `wasm32-unknown-unknown` compatible.

use crate::{Node, APP};

const UP: u8 = 1;
const DOWN: u8 = 2;
const LEFT: u8 = 4;
const RIGHT: u8 = 8;
const VAR_WIDTH: usize = 4;

/// Default maximum canvas area (`width * height`) before refusing to allocate.
pub const DEFAULT_MAX_CELLS: usize = 250_000;

/// Layout style for application bridges (John Tromp's Lambda Diagrams).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum DiagramStyle {
    /// Connect leftmost stems (`├───┘`), uniform left-aligned routing.
    #[default]
    Standard,
    /// Connect nearest deepest stems (`└───┤   ├───┘`), tighter symmetric routing.
    Alt,
}

/// Output character set for box-drawing lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Charset {
    /// Unicode box-drawing glyphs (`─│┌┐└┘├┤┬┴┼`).
    #[default]
    Unicode,
    /// Portable 7-bit ASCII glyphs (`-|+`).
    Ascii,
}

struct Canvas {
    width: usize,
    height: usize,
    cells: Vec<u8>,
}

impl Canvas {
    fn new(width: usize, height: usize, max_cells: usize) -> Option<Self> {
        let area = width.checked_mul(height)?;
        if area == 0 || area > max_cells {
            return None;
        }
        Some(Self {
            width,
            height,
            cells: vec![0u8; area],
        })
    }

    #[inline]
    fn or_cell(&mut self, x: usize, y: usize, bits: u8) {
        self.cells[y * self.width + x] |= bits;
    }

    fn draw_lam_bar(&mut self, x0: usize, x1: usize, y: usize) {
        for x in x0..=x1 {
            self.or_cell(x, y, LEFT | RIGHT);
        }
    }

    fn draw_app_bridge(&mut self, x0: usize, x1: usize, y: usize) {
        self.or_cell(x0, y, RIGHT);
        for x in (x0 + 1)..x1 {
            self.or_cell(x, y, LEFT | RIGHT);
        }
        self.or_cell(x1, y, LEFT);
    }

    fn draw_vert(&mut self, x: usize, y0: usize, y1: usize) {
        if y0 >= y1 {
            return;
        }
        self.or_cell(x, y0, DOWN);
        for y in (y0 + 1)..y1 {
            self.or_cell(x, y, UP | DOWN);
        }
        self.or_cell(x, y1, UP);
    }

    fn to_string(&self, charset: Charset) -> String {
        let mut out = String::with_capacity(self.height * (self.width + 1));
        for y in 0..self.height {
            if y > 0 {
                out.push('\n');
            }
            let row = &self.cells[y * self.width..(y + 1) * self.width];
            let end = row.iter().rposition(|&b| b != 0).map_or(0, |p| p + 1);
            for &mask in &row[..end] {
                out.push(mask_to_char(mask, charset));
            }
        }
        out
    }
}

#[inline]
fn mask_to_char(mask: u8, charset: Charset) -> char {
    const UNICODE: [char; 16] = [
        ' ', '│', '│', '│', '─', '┘', '┐', '┤', '─', '└', '┌', '├', '─', '┴', '┬', '┼',
    ];
    match charset {
        Charset::Unicode => UNICODE[(mask & 0x0F) as usize],
        Charset::Ascii => match ((mask & (UP | DOWN)) != 0, (mask & (LEFT | RIGHT)) != 0) {
            (false, false) => ' ',
            (true, false) => '|',
            (false, true) => '-',
            (true, true) => '+',
        },
    }
}

fn measure(tree: &[Node], max_cells: usize) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = tree.len();
    if n == 0 {
        return None;
    }
    let (mut width, mut height) = (vec![0usize; n], vec![0usize; n]);
    for i in (0..n).rev() {
        let node = tree[i];
        let k = usize::try_from(node.k).ok().filter(|&k| k <= max_cells)?;
        if node.v == APP {
            let r = node.right;
            if r <= i + 1 || r >= n {
                return None;
            }
            let w = width[i + 1]
                .checked_add(width[r])
                .filter(|&w| w <= max_cells)?;
            let h = k
                .checked_add(height[i + 1].max(height[r]))?
                .checked_add(1)?;
            if h > max_cells {
                return None;
            }
            width[i] = w;
            height[i] = h;
        } else {
            width[i] = VAR_WIDTH;
            height[i] = k;
        }
    }
    Some((width, height))
}

/// Render a closed preorder `&[Node]` tape into a Tromp lambda diagram using [`DEFAULT_MAX_CELLS`].
pub fn render(tree: &[Node], style: DiagramStyle, charset: Charset) -> Option<String> {
    render_with_limit(tree, style, charset, DEFAULT_MAX_CELLS)
}

/// Render a closed preorder `&[Node]` tape into a Tromp lambda diagram, returning `None`
/// if the tree is empty/invalid or its canvas exceeds `max_cells`.
pub fn render_with_limit(
    tree: &[Node],
    style: DiagramStyle,
    charset: Charset,
    max_cells: usize,
) -> Option<String> {
    let (width, height) = measure(tree, max_cells)?;
    let mut canvas = Canvas::new(
        width[0].checked_sub(1)?,
        height[0].checked_add(1)?,
        max_cells,
    )?;
    enum Task {
        Enter(usize, usize, usize, bool),
        FinishApp(usize, bool),
        PopBinders(usize),
    }
    let (mut binder_y, mut stems) = (Vec::new(), Vec::new());
    let mut stack = vec![Task::Enter(0, 0, 0, false)];

    while let Some(task) = stack.pop() {
        match task {
            Task::PopBinders(count) => binder_y.truncate(binder_y.len() - count),
            Task::FinishApp(y_app, prefer_right) => {
                let (rx, ry) = stems.pop()?;
                let (lx, ly) = stems.pop()?;
                canvas.draw_vert(lx, ly, y_app);
                canvas.draw_vert(rx, ry, y_app);
                canvas.draw_app_bridge(lx, rx, y_app);
                stems.push((if prefer_right { rx } else { lx }, y_app));
            }
            Task::Enter(idx, x, y, prefer_right) => {
                let node = tree[idx];
                let k = node.k as usize;
                if k > 0 {
                    let bar_end = x + width[idx] - 2;
                    for off in 0..k {
                        canvas.draw_lam_bar(x, bar_end, y + off);
                        binder_y.push(y + off);
                    }
                    stack.push(Task::PopBinders(k));
                }
                let inner_y = y + k;
                if node.v == APP {
                    let (left, right) = (idx + 1, node.right);
                    let y_app = inner_y + height[left].max(height[right]);
                    stack.push(Task::FinishApp(y_app, prefer_right));
                    stack.push(Task::Enter(right, x + width[left], inner_y, false));
                    stack.push(Task::Enter(
                        left,
                        x,
                        inner_y,
                        matches!(style, DiagramStyle::Alt),
                    ));
                } else {
                    let &by = binder_y.get(usize::try_from(node.v).ok()?)?;
                    stems.push((x + 1, by));
                }
            }
        }
    }

    let (root_x, root_y) = stems.pop()?;
    if !stems.is_empty() {
        return None;
    }
    canvas.draw_vert(root_x, root_y, height[0]);
    Some(canvas.to_string(charset))
}
