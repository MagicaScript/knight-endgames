//! Rule out shorter forces on the infinite lattice. White has the extra
//! option to pass. In each node we retain every move with both endpoints
//! inside the current test window. See the locality argument in the paper.

type Square = i32;
const STRIDE: i32 = 80;
const CENTRE: Square = 40 + 40 * STRIDE;
const KING: [i32; 8] = [
    -1 - STRIDE,
    -STRIDE,
    1 - STRIDE,
    -1,
    1,
    -1 + STRIDE,
    STRIDE,
    1 + STRIDE,
];
const KNIGHT: [i32; 8] = [
    -1 - 2 * STRIDE,
    1 - 2 * STRIDE,
    -2 - STRIDE,
    2 - STRIDE,
    -2 + STRIDE,
    2 + STRIDE,
    -1 + 2 * STRIDE,
    1 + 2 * STRIDE,
];

fn distance(x: Square, y: Square) -> i32 {
    (x % STRIDE - y % STRIDE)
        .abs()
        .max((x / STRIDE - y / STRIDE).abs())
}

struct Board {
    knights: [bool; 6400],
    cover: [i8; 6400],
    white: Option<Square>,
    tested: [u64; 5],
}

impl Board {
    fn lattice(s: i32, royal: bool) -> Self {
        let mut b = Self {
            knights: [false; 6400],
            cover: [0; 6400],
            white: None,
            tested: [0; 5],
        };
        for y in -20..=20 {
            for x in -20..=20 {
                if (x, y) == (0, 0) || x % s != 0 || y % s != 0 {
                    continue;
                }
                let p = CENTRE + x + y * STRIDE;
                if royal && (x, y) == (s, 0) {
                    b.king(p)
                } else {
                    b.knight(p, 1)
                }
            }
        }
        b
    }

    fn king(&mut self, to: Square) {
        if let Some(old) = self.white {
            for d in KING {
                self.cover[(old + d) as usize] -= 1;
            }
        }
        self.white = Some(to);
        for d in KING {
            self.cover[(to + d) as usize] += 1;
        }
    }
    fn knight(&mut self, p: Square, sign: i8) {
        debug_assert_eq!(self.knights[p as usize], sign < 0);
        self.knights[p as usize] = sign > 0;
        for d in KNIGHT {
            self.cover[(p + d) as usize] += sign;
        }
    }
    fn clear(&self, p: Square) -> bool {
        self.white != Some(p) && !self.knights[p as usize]
    }
    fn safe(&self, p: Square) -> bool {
        self.white != Some(p) && self.cover[p as usize] == 0
    }

    // The initial Black square is safe. Only a knight can give check,
    // and a checking knight controls at most one of its eight neighbors.
    fn mate_one(&mut self, z: Square) -> bool {
        let mut need = None;
        for d in KING {
            if self.safe(z + d) {
                if need.is_some() {
                    return false;
                }
                need = Some(z + d);
            }
        }
        for d in KNIGHT {
            let target = z + d;
            if !self.clear(target) {
                continue;
            }
            if let Some(exit) = need {
                if !KNIGHT.contains(&(exit - target)) {
                    continue;
                }
            }
            for step in KNIGHT {
                let from = target + step;
                if !self.knights[from as usize] {
                    continue;
                }
                self.knight(from, -1);
                self.knight(target, 1);
                let mates = KING.into_iter().all(|e| !self.safe(z + e));
                self.knight(target, -1);
                self.knight(from, 1);
                if mates {
                    return true;
                }
            }
        }
        false
    }
    fn wins_after(&mut self, z: Square, left: i32) -> bool {
        let mut moved = false;
        for step in KING {
            let new = z + step;
            if !self.safe(new) {
                continue;
            }
            moved = true;
            let captured = self.knights[new as usize];
            if captured {
                self.knight(new, -1);
            }
            let wins = self.wins(new, left);
            if captured {
                self.knight(new, 1);
            }
            if !wins {
                return false;
            }
        }
        moved || !self.safe(z)
    }
    fn wins(&mut self, z: Square, h: i32) -> bool {
        debug_assert!(self.safe(z) && self.clear(z));
        self.tested[h as usize] += 1;
        if h == 1 {
            return self.mate_one(z);
        }
        if self.wins_after(z, h - 1) {
            return true;
        } // White pass
        let r = 3 * h + 1;
        if let Some(from) = self.white {
            if distance(from, z) <= r {
                for d in KING {
                    let to = from + d;
                    if !(2..=r).contains(&distance(to, z)) || !self.clear(to) {
                        continue;
                    }
                    self.king(to);
                    let wins = self.wins_after(z, h - 1);
                    self.king(from);
                    if wins {
                        return true;
                    }
                }
            }
        }
        for y in -r..=r {
            for x in -r..=r {
                let from = z + x + y * STRIDE;
                if !self.knights[from as usize] {
                    continue;
                }
                for d in KNIGHT {
                    let to = from + d;
                    if to == z || distance(to, z) > r || !self.clear(to) {
                        continue;
                    }
                    self.knight(from, -1);
                    self.knight(to, 1);
                    let wins = self.wins_after(z, h - 1);
                    self.knight(to, -1);
                    self.knight(from, 1);
                    if wins {
                        return true;
                    }
                }
            }
        }
        false
    }
}

fn main() {
    for d in KNIGHT {
        assert!(KING.iter().filter(|&&s| KNIGHT.contains(&(s - d))).count() <= 1);
    }
    for s in [2, 3] {
        for royal in [false, true] {
            for black in [false, true] {
                let mut board = Board::lattice(s, royal);
                let h = if s == 3 {
                    3
                } else if royal && black {
                    1
                } else {
                    2
                };
                let ok = if black {
                    !board.wins_after(CENTRE, h)
                } else {
                    !board.wins(CENTRE, h)
                };
                assert!(
                    ok,
                    "shorter strategy requires investigation at s={s}, king={royal}, Black starts={black}"
                );
                let mover = if black { "Black" } else { "White" };
                println!(
                    "s={s}  king={royal}  first={mover}  survives {h} White moves  nodes {:?}",
                    &board.tested[1..=h as usize]
                );
            }
        }
    }
}
