import Std

/-!
Quantitative part of the knight escape argument.
The full capacities ignore the cap at P. At the last level the actual
growth factor is rounded up only far enough to cover all P labels.
Logarithms in the final bound are base two.
-/

namespace Escape

def capacity : Nat → Nat
  | 0 => 10^18
  | j+1 => capacity j * (capacity j / (10^9 * 2^(j+1)))

def exponent (j : Nat) := 6 * 2^j + 12 + j

theorem capacity_lower (j : Nat) : 10^(exponent j) ≤ capacity j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hden : 10^9 * 2^(j+1) ≤ 10^(10+j) := by
      rw [show 10+j = 9+(j+1) by omega, Nat.pow_add 10 9 (j+1)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) _)
    have hfactor : 10^(6*2^j+1) ≤ capacity j / (10^9 * 2^(j+1)) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr
      apply Nat.le_trans (Nat.mul_le_mul_left _ hden)
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)) ih
    have h := Nat.mul_le_mul ih hfactor
    rw [← Nat.pow_add] at h
    rw [capacity, show exponent (j+1) = exponent j + (6*2^j+1) by
      unfold exponent
      rw [Nat.pow_succ]
      omega]
    exact h

theorem capacity_pos (j : Nat) : 0 < capacity j :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (capacity_lower j)

theorem budget (j : Nat) : 10^18 * 2^j ≤ capacity j := by
  apply Nat.le_trans _ (capacity_lower j)
  apply Nat.le_trans (Nat.mul_le_mul_left (10^18) (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) j))
  rw [← Nat.pow_add]
  have h : 0 < 2^j := Nat.pow_pos (by decide)
  exact Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)

theorem growth (j : Nat) : 2 ≤ capacity j / (10^9 * 2^(j+1)) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr
  rw [Nat.pow_succ]
  have h := budget j
  omega

theorem bracket (P : Nat) (hP : capacity 0 < P) :
    ∃ j, capacity j < P ∧ P ≤ capacity (j+1) := by
  suffices ∀ k : Nat, P ≤ capacity k → ∃ j, capacity j < P ∧ P ≤ capacity (j+1) by
    apply this P
    have h := budget P
    have h' : P < 2^P := Nat.lt_two_pow_self
    omega
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h
    by_cases hsmall : P ≤ capacity k
    · exact ih hsmall
    exact ⟨k, by omega, h⟩

def finalFactor (P j : Nat) := (P + capacity j - 1) / capacity j

theorem last_step (P j : Nat) (lo : capacity j < P) (hi : P ≤ capacity (j+1)) :
    2 ≤ finalFactor P j ∧
    finalFactor P j ≤ capacity j / (10^9 * 2^(j+1)) ∧
    P ≤ finalFactor P j * capacity j ∧ finalFactor P j * capacity j < 2 * P := by
  have positive := capacity_pos j
  have cover := Nat.lt_mul_div_succ (P + capacity j - 1) positive
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at cover
  have upper := Nat.div_mul_le_self (P + capacity j - 1) (capacity j)
  unfold finalFactor
  refine ⟨(Nat.le_div_iff_mul_le positive).mpr (by omega), ?_, by omega, by omega⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  rw [Nat.succ_mul, Nat.mul_comm]
  rw [capacity] at hi
  omega

theorem fast_labels (b M j : Nat) (hb : b ≤ M / (10^9 * 2^j)) :
    1000 * 2^j * (10^6 * b) ≤ M := by
  have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mp hb
  grind

theorem scale_overhead (P j : Nat) (lo : capacity j < P) :
    (10^6)^(j+1) ≤ P.log2^20 := by
  have lower := Nat.le_trans (capacity_lower j) (Nat.le_of_lt lo)
  have small : 2^(2^(j+1)) ≤ P := by
    apply Nat.le_trans _ lower
    apply Nat.le_trans (Nat.pow_le_pow_left (show 2 ≤ 10 by decide) _)
    exact Nat.pow_le_pow_right (by decide) (by unfold exponent; rw [Nat.pow_succ]; omega)
  have hlog := (Nat.le_log2 (show P ≠ 0 by omega)).mpr small
  apply Nat.le_trans _ (Nat.pow_le_pow_left hlog 20)
  rw [← Nat.pow_mul 2 (j+1) 20, Nat.mul_comm (j+1) 20, Nat.pow_mul 2 20 (j+1)]
  exact Nat.pow_le_pow_left (show 10^6 ≤ 2^20 by decide) _

/-- The normalized top length s_L M₀/s₀ is bounded by twice the
population times the twentieth power of its binary logarithm. -/
theorem top_length (P : Nat) (hP : capacity 0 < P) :
    ∃ j b, capacity j < P ∧ P ≤ capacity (j+1) ∧
      2 ≤ b ∧ b ≤ capacity j / (10^9 * 2^(j+1)) ∧
      P ≤ b * capacity j ∧
      (10^6)^(j+1) * (b * capacity j) ≤ 2 * P * P.log2^20 := by
  obtain ⟨j, lo, hi⟩ := bracket P hP
  obtain ⟨low, high, cover, excess⟩ := last_step P j lo hi
  refine ⟨j, finalFactor P j, lo, hi, low, high, cover, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul (scale_overhead P j lo) (Nat.le_of_lt excess))
    (Nat.le_of_eq (Nat.mul_comm _ _))

theorem square_bound (P j : Nat) (lo : capacity j < P) (hi : P ≤ capacity (j+1)) :
    ((10^6)^(j+1) * (finalFactor P j * capacity j))^2 ≤ 4 * P^2 * P.log2^40 := by
  have excess := (last_step P j lo hi).2.2.2
  have h := Nat.mul_le_mul (scale_overhead P j lo) (Nat.le_of_lt excess)
  apply Nat.le_trans (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_pow, ← Nat.pow_mul P.log2 20 2, Nat.mul_pow 2 P 2, Nat.mul_comm]
  exact Nat.le_refl _

end Escape
