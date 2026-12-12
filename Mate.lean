import Std

/-!
One-based coordinates. Black may capture an occupied knight square.
A knight never attacks its own square, so testing attacks on a landing
square gives the same result before and after removing its occupant.
-/

namespace KnightMate

structure Square where
  x : Nat
  y : Nat
deriving DecidableEq

def inside (n : Nat) (p : Square) : Prop :=
  1 ≤ p.x ∧ p.x ≤ n ∧ 1 ≤ p.y ∧ p.y ≤ n

def near (p q : Square) : Prop :=
  p.x ≤ q.x + 1 ∧ q.x ≤ p.x + 1 ∧ p.y ≤ q.y + 1 ∧ q.y ≤ p.y + 1

def separatedBy (d a b : Nat) : Prop := a + d = b ∨ b + d = a

def jump (p q : Square) : Prop :=
  (separatedBy 1 p.x q.x ∧ separatedBy 2 p.y q.y) ∨
  (separatedBy 2 p.x q.x ∧ separatedBy 1 p.y q.y)

def attacked (a b c k : Square) : Prop := jump a k ∨ jump b k ∨ jump c k

def legal (n : Nat) (wk a b c bk : Square) : Prop :=
  inside n wk ∧ inside n bk ∧ inside n a ∧ inside n b ∧ inside n c ∧
  ¬ near wk bk ∧ wk ≠ a ∧ wk ≠ b ∧ wk ≠ c ∧ bk ≠ a ∧ bk ≠ b ∧ bk ≠ c ∧
  a ≠ b ∧ a ≠ c ∧ b ≠ c

def reply (n : Nat) (wk a b c bk q : Square) : Prop :=
  inside n q ∧ q ≠ bk ∧ near bk q ∧ ¬ near wk q ∧ ¬ attacked a b c q

def matesByKnightMove (n : Nat) (wk a b c bk target : Square) : Prop :=
  legal n wk a b c bk ∧ ¬ attacked a b c bk ∧
  jump a target ∧ legal n wk target b c bk ∧ attacked target b c bk ∧
  ∀ q, ¬ reply n wk target b c bk q

theorem corner_mate (n : Nat) (hn : n ≥ 4) :
    matesByKnightMove n ⟨3,2⟩ ⟨4,4⟩ ⟨3,3⟩ ⟨1,4⟩ ⟨1,1⟩ ⟨2,3⟩ := by
  simp [matesByKnightMove, legal, attacked, jump, near, separatedBy, inside, reply]
  grind

theorem every_size_has_mate (n : Nat) (hn : n ≥ 4) :
    ∃ wk a b c bk target, matesByKnightMove n wk a b c bk target :=
  ⟨_, _, _, _, _, _, corner_mate n hn⟩

def interior (n : Nat) (p : Square) : Prop :=
  2 ≤ p.x ∧ p.x < n ∧ 2 ≤ p.y ∧ p.y < n

def close (r : Nat) (p q : Square) : Prop :=
  p.x ≤ q.x + r ∧ q.x ≤ p.x + r ∧ p.y ≤ q.y + r ∧ q.y ≤ p.y + r

def far (r : Nat) (a b c d q : Square) : Prop :=
  ¬ close r a q ∧ ¬ close r b q ∧ ¬ close r c q ∧ ¬ close r d q

private theorem pigeonhole (a b c d e : Nat) (ha : a < 4) (hb : b < 4)
    (hc : c < 4) (hd : d < 4) (he : e < 4) :
    a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨ c = d ∨ c = e ∨ d = e := by
  omega

private def testSquare (r i : Nat) : Square :=
  if i = 0 then ⟨2,2⟩ else if i = 1 then ⟨2,4*r+4⟩ else
  if i = 2 then ⟨4*r+4,2⟩ else if i = 3 then ⟨4*r+4,4*r+4⟩ else ⟨2*r+3,2*r+3⟩

private theorem separated (r i j : Nat) (hi : i < j) (hj : j < 5) (p : Square)
    (h : close r p (testSquare r i)) (h' : close r p (testSquare r j)) : False := by
  unfold close testSquare at *
  grind

theorem interior_choice (r n : Nat) (hn : n ≥ 4*r+5) (a b c d : Square) :
    ∃ q, interior n q ∧ far r a b c d q := by
  apply Classical.byContradiction
  intro h
  let piece := fun i : Nat => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have covered (i : Nat) : ∃ t, t < 4 ∧ close r (piece t) (testSquare r i) := by
    have inside' : interior n (testSquare r i) := by
      unfold interior testSquare
      grind
    by_cases ha : close r a (testSquare r i)
    · exact ⟨0, by decide, ha⟩
    by_cases hb : close r b (testSquare r i)
    · exact ⟨1, by decide, hb⟩
    by_cases hc : close r c (testSquare r i)
    · exact ⟨2, by decide, hc⟩
    by_cases hd : close r d (testSquare r i)
    · exact ⟨3, by decide, hd⟩
    exact False.elim (h ⟨_, inside', ha, hb, hc, hd⟩)
  obtain ⟨i, hi, ai⟩ := covered 0
  obtain ⟨j, hj, aj⟩ := covered 1
  obtain ⟨k, hk, ak⟩ := covered 2
  obtain ⟨l, hl, al⟩ := covered 3
  obtain ⟨m, hm, am⟩ := covered 4
  rcases pigeonhole i j k l m hi hj hk hl hm with e|e|e|e|e|e|e|e|e|e <;>
    subst_vars <;> solve
      | exact separated r 0 1 (by decide) (by decide) _ ai aj
      | exact separated r 0 2 (by decide) (by decide) _ ai ak
      | exact separated r 0 3 (by decide) (by decide) _ ai al
      | exact separated r 0 4 (by decide) (by decide) _ ai am
      | exact separated r 1 2 (by decide) (by decide) _ aj ak
      | exact separated r 1 3 (by decide) (by decide) _ aj al
      | exact separated r 1 4 (by decide) (by decide) _ aj am
      | exact separated r 2 3 (by decide) (by decide) _ ak al
      | exact separated r 2 4 (by decide) (by decide) _ ak am
      | exact separated r 3 4 (by decide) (by decide) _ al am

def wellPlaced (n : Nat) (wk a b c : Square) : Prop :=
  inside n wk ∧ inside n a ∧ inside n b ∧ inside n c ∧
  wk ≠ a ∧ wk ≠ b ∧ wk ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def generalWin (win : Nat → Square → Square → Square → Square → Square → Prop)
    (n : Nat) : Prop :=
  4 ≤ n ∧ ∃ wk a b c, wellPlaced n wk a b c ∧
    ∀ q, interior n q → legal n wk a b c q → ¬ attacked a b c q → win n wk a b c q

private theorem local_safety (r : Nat) (p q : Square) (h : ¬ close (max 2 r) p q) :
    q ≠ p ∧ ¬ near p q ∧ ¬ jump p q ∧ ¬ close r p q := by
  unfold close at h
  have htwo : 2 ≤ max 2 r := by omega
  have hrad : r ≤ max 2 r := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    subst q
    omega
  · unfold near
    omega
  · unfold jump separatedBy
    omega
  · unfold close
    omega

/-- The geometric implication of Li's Theorem 1.1 for any predicate
of forcing mate. The game-theoretic escape result is a hypothesis. -/
theorem eventual_failure (win : Nat → Square → Square → Square → Square → Square → Prop)
    (radius threshold : Nat)
    (escape : ∀ n, threshold ≤ n → ∀ wk a b c q, legal n wk a b c q →
      ¬ attacked a b c q → far radius wk a b c q → ¬ win n wk a b c q) :
    ∃ N, ∀ n, N ≤ n → ¬ generalWin win n := by
  let r := max 2 radius
  refine ⟨max threshold (4*r+5), ?_⟩
  intro n hn h
  obtain ⟨_, wk, a, b, c, placed, force⟩ := h
  obtain ⟨q, hq, sep⟩ := interior_choice r n (by omega) wk a b c
  obtain ⟨_, safeK, _, farK⟩ := local_safety radius wk q sep.1
  obtain ⟨neqA, _, safeA, farA⟩ := local_safety radius a q sep.2.1
  obtain ⟨neqB, _, safeB, farB⟩ := local_safety radius b q sep.2.2.1
  obtain ⟨neqC, _, safeC, farC⟩ := local_safety radius c q sep.2.2.2
  obtain ⟨hw, ha, hb, hc, wa, wb, wc, ab, ac, bc⟩ := placed
  have insideQ : inside n q := by unfold interior at hq; unfold inside; omega
  have valid : legal n wk a b c q :=
    ⟨hw, insideQ, ha, hb, hc, safeK, wa, wb, wc, neqA, neqB, neqC, ab, ac, bc⟩
  have safe : ¬ attacked a b c q := by unfold attacked; grind
  exact escape n (by omega) wk a b c q valid safe ⟨farK, farA, farB, farC⟩
    (force q hq valid safe)

end KnightMate
