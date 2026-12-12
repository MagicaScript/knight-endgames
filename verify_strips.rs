//! Independent check of the four finite strip certificates in Muxi Li,
//! A lone king against a king and knights on large finite chessboards,
//! arXiv:2612.15793v1, Section 3 and Appendix A.
//!
//! The board is unbounded. Offsets are measured from the black king,
//! with north increasing the second coordinate. A zero offset denotes
//! an absent knight, and a zero white displacement denotes a pass.

use std::collections::BTreeMap;
use std::fs;
use std::ops::{Add, Sub};
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Point(i32, i32);

impl Point {
    fn radius(self) -> i32 {
        self.0.abs().max(self.1.abs())
    }

    fn sum(self) -> i32 {
        self.0 + self.1
    }

    fn attacks(self) -> bool {
        self.0 * self.0 + self.1 * self.1 == 5
    }

    fn reflect(self) -> Self {
        Point(self.1, self.0)
    }

    fn relative_to(self, step: Point) -> Self {
        if self == ZERO { ZERO } else { self - step }
    }
}

impl Add for Point {
    type Output = Self;

    fn add(self, p: Self) -> Self {
        Point(self.0 + p.0, self.1 + p.1)
    }
}

impl Sub for Point {
    type Output = Self;

    fn sub(self, p: Self) -> Self {
        Point(self.0 - p.0, self.1 - p.1)
    }
}

const ZERO: Point = Point(0, 0);
const STEPS: [Point; 8] = [
    Point(0, 1), Point(1, 1), Point(-1, 1), Point(1, 0),
    Point(-1, 0), Point(0, -1), Point(1, -1), Point(-1, -1),
];
const JUMPS: [Point; 8] = [
    Point(2, 1), Point(1, 2), Point(-2, 1), Point(-1, 2),
    Point(2, -1), Point(1, -2), Point(-2, -1), Point(-1, -2),
];

fn points(radius: i32) -> impl Iterator<Item = Point> {
    (-radius..=radius).flat_map(move |x| (-radius..=radius).map(move |y| Point(x, y)))
}

fn rows<const N: usize>(path: &Path) -> Vec<[i32; N]> {
    fs::read_to_string(path)
        .unwrap()
        .lines()
        .skip(1)
        .map(|line| {
            let fields: Vec<_> = line
                .split([',', ' '])
                .filter(|s| !s.is_empty())
                .map(|field| field.parse::<i32>().unwrap())
                .collect();
            fields.try_into().unwrap()
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Direction {
    North,
    Diagonal,
}

use Direction::*;

impl Direction {
    fn transverse(self, step: Point) -> i32 {
        match self {
            North => step.0,
            Diagonal => step.0 - step.1,
        }
    }
}

fn verify_king(root: &Path, direction: Direction) {
    let (file, width, maximum, expected) = match direction {
        North => ("K/axis.csv", 10, 20, 7392),
        Diagonal => ("K/diagonal.csv", 11, 13, 8096),
    };
    let mut table = BTreeMap::new();
    for [z, x, y, value] in rows(&root.join(file)) {
        let p = Point(x, y);
        assert!(z.abs() <= width && (2..=7).contains(&p.radius()));
        assert!((1..=maximum).contains(&value));
        assert!(table.insert((z, p), value).is_none());
    }
    let potential = |z, p| table.get(&(z, p)).copied().unwrap_or(0);
    let mut count = 0;
    for z in -width..=width {
        for p in points(9).filter(|p| p.radius() >= 2) {
            let good = STEPS.into_iter().any(|b| {
                let next_z = z + direction.transverse(b);
                if next_z.abs() > width || (p - b).radius() < 2 {
                    return false;
                }
                [ZERO].into_iter().chain(STEPS).all(|w| {
                    let q = p - b + w;
                    if q.radius() < 2 {
                        return true;
                    }
                    let pass = i32::from(w == ZERO);
                    let cost = match direction {
                        North => 10 * pass + 10 * (q.1 - p.1) - 3 * b.1,
                        Diagonal => 4 * pass + 2 * (q.sum() - p.sum()) - b.sum(),
                    };
                    cost + potential(next_z, q) <= potential(z, p)
                })
            });
            assert!(good, "King {direction:?}: no step at {z}, {p:?}");
            count += 1;
        }
    }
    assert_eq!(count, expected);
    println!("King {direction:?}  {count} states");
}

struct Knights {
    direction: Direction,
    levels: i32,
    support: i32,
    single: Vec<i16>,
    pair: Vec<i16>,
}

impl Knights {
    fn index(&self, p: Point) -> usize {
        let side = 2 * self.support + 1;
        ((p.0 + self.support) * side + p.1 + self.support) as usize
    }

    fn stride(&self) -> usize {
        (2 * self.support + 1).pow(2) as usize
    }

    fn pair_index(&self, z: i32, a: Point, b: Point) -> usize {
        let size = self.stride();
        let (i, j) = (self.index(a.min(b)), self.index(a.max(b)));
        z as usize * (size * (size - 1) / 2) + j * (j - 1) / 2 + i
    }

    fn singleton(&self, z: i32, p: Point) -> i32 {
        if p.radius() > 6 || self.direction == North {
            0
        } else {
            self.single[z as usize * self.stride() + self.index(p)] as i32
        }
    }

    fn potential(&self, z: i32, a: Point, b: Point) -> i32 {
        if a != ZERO && b != ZERO && a.radius().max(b.radius()) <= self.support {
            let stored = self.pair[self.pair_index(z, a, b)];
            if stored != i16::MIN {
                return stored as i32;
            }
        }
        self.singleton(z, a).max(self.singleton(z, b))
    }

    fn load(root: &Path, direction: Direction) -> Self {
        let (file, levels, support, maximum) = match direction {
            North => ("NN_axis/fast.csv", 28, 16, 40),
            Diagonal => ("NN_diag/cert15b.txt", 15, 10, 1176),
        };
        let mut tables = Self {
            direction, levels, support, single: Vec::new(), pair: Vec::new(),
        };
        let n = tables.stride();
        tables.single.resize(n * levels as usize, 0);
        tables.pair.resize(n * (n - 1) / 2 * levels as usize, i16::MIN);
        for [z, ax, ay, bx, by, value] in rows(&root.join(file)) {
            let (a, b) = (Point(ax, ay), Point(bx, by));
            assert!((0..levels).contains(&z));
            assert!(a.radius().max(b.radius()) <= support && a != b && a != ZERO);
            assert!((0..=maximum).contains(&value) || (direction == North && value == -1));
            if b == ZERO {
                assert!(direction == Diagonal && a.radius() <= 6 && value <= 24);
                let key = z as usize * n + tables.index(a);
                tables.single[key] = value as i16;
            } else {
                let key = tables.pair_index(z, a, b);
                tables.pair[key] = value as i16;
                if direction == Diagonal {
                    let mirror = tables.pair_index(14 - z, a.reflect(), b.reflect());
                    tables.pair[mirror] = value as i16;
                }
            }
        }
        tables
    }

    fn witness(&self, z: i32, a: Point, b: Point, value: i32, step: Point) -> bool {
        let next_z = z + self.direction.transverse(step);
        if !(0..self.levels).contains(&next_z) {
            return false;
        }
        let accelerated = self.direction == Diagonal && (a == ZERO || b == ZERO);
        if accelerated && (step.0 < 0 || step.1 < 0) {
            return false;
        }
        let (c, d) = (a.relative_to(step), b.relative_to(step));
        if c.attacks() || d.attacks() {
            return false;
        }
        if self.direction == North && (c == ZERO || d == ZERO) {
            return true;
        }

        let reply = |u: Point, v: Point, jump: Point| {
            let next = self.potential(next_z, u, v);
            if next < 0 {
                return false;
            }
            let pass = jump == ZERO;
            let cost = match self.direction {
                North => 1 + 4 * i32::from(pass) + 2 * (u.1 + v.1 - a.1 - b.1) - 2 * step.1,
                Diagonal => {
                    let discount = if pass { 0 } else { 3 - jump.sum() };
                    let base = 151 - 143 * step.sum() - 50 * discount;
                    if accelerated { base.max(8 * (4 - 3 * step.sum())) } else { base }
                }
            };
            cost + next <= value
        };
        if !reply(c, d, ZERO) {
            return false;
        }
        for (piece, other) in [(c, d), (d, c)] {
            if piece == ZERO {
                continue;
            }
            for jump in JUMPS {
                let target = piece + jump;
                if target != ZERO && target != other && !reply(target, other, jump) {
                    return false;
                }
            }
        }
        true
    }

    fn verify(&self) {
        let (radius, expected, exceptions) = match self.direction {
            North => (19, 32_324_316, 4),
            Diagonal => (13, 3_980_355, 0),
        };
        let mut offsets: Vec<_> = points(radius).filter(|p| *p != ZERO).collect();
        if self.direction == Diagonal {
            offsets.push(ZERO);
        }
        let mut count = 0;
        let mut excluded = 0;
        for z in 0..self.levels {
            for (i, &a) in offsets.iter().enumerate() {
                let start = if a == ZERO { i } else { i + 1 };
                for &b in &offsets[start..] {
                    let value = self.potential(z, a, b);
                    let forbidden = self.direction == North
                        && ((z == 0 && a.0 == -1) || (z == 27 && a.0 == 1))
                        && b.0 == a.0 && b.1 == a.1 + 1 && (-1..=0).contains(&a.1);
                    assert_eq!(value < 0, forbidden);
                    if forbidden {
                        excluded += 1;
                        continue;
                    }
                    let ok = STEPS.into_iter().any(|s| self.witness(z, a, b, value, s));
                    assert!(ok, "Knights {:?}: no step at {z}, {a:?}, {b:?}", self.direction);
                    count += 1;
                }
            }
        }
        assert_eq!((count, excluded), (expected, exceptions));
        println!("Knights {:?}  {count} states, {excluded} exclusions", self.direction);
    }
}

fn main() {
    let arg = std::env::args_os().nth(1).expect("expected Li's anc directory");
    let root = Path::new(&arg);
    for direction in [North, Diagonal] {
        verify_king(root, direction);
        Knights::load(root, direction).verify();
    }
}
