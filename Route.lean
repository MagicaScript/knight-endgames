import Std

/-!
Exact rational estimates for the escape argument. The route calculation
is coordinatewise, so it applies separately to the independent signs
used for the two coordinates. All distances are in child-step units.
-/

namespace Escape

theorem weighted_contact (A P D : Rat) (ha : -200 ≤ A) (hp : P ≤ 39 / 100 * A + 200)
    (hc : D ≤ 5 / 8 * (A + 510) + 15 / 16 * P ∨
          D ≤ 2 / 3 * (A + 510) + 5 / 6 * P) :
    D ≤ 992 / 1000 * A + 1000 := by
  grind

theorem weighted_run (a b c D : Rat)
    (contact : D ≤ 992 / 1000 * a + 1000 + 15 / 16 * (b + 4) + 2 * (15 / 16))
    (other : 0 ≤ b) (exceptional : -3 ≤ c) (progress : a + b + c ≤ 10^9 + 2) :
    D < 999 / 1000 * 10^9 := by
  grind

def within (x r : Rat) : Prop := -r ≤ x ∧ x ≤ r

/-- The signed child motion points to the next waypoint, with either
sign allowed on a tie. Deviations up to one quarter are adversarial. -/
def tracks (gap movement : Rat) : Prop :=
  (0 ≤ gap ∧ 3 / 4 ≤ movement ∧ movement ≤ 5 / 4) ∨
  (gap ≤ 0 ∧ -5 / 4 ≤ movement ∧ movement ≤ -3 / 4)

theorem feedback (error increment movement : Rat)
    (prior : within error (5 / 4)) (pace : within increment (1 / 2))
    (response : tracks (error + increment) movement) :
    within (error + increment - movement) (5 / 4) := by
  unfold within at *
  unfold tracks at response
  grind

/-- Each waypoint may depend on preceding moves. No advance knowledge
of future motion errors is needed. -/
theorem track_route (reference actual : Nat → Rat) (start : reference 0 = actual 0)
    (pace : ∀ t, within (reference (t+1) - reference t) (1 / 2))
    (response : ∀ t, tracks (reference (t+1) - actual t) (actual (t+1) - actual t))
    (t : Nat) : within (reference t - actual t) (5 / 4) := by
  induction t with
  | zero =>
    unfold within
    grind
  | succ t ih =>
    have prev := pace t
    have next := response t
    have gap : reference t - actual t + (reference (t+1) - reference t) =
        reference (t+1) - actual t := by grind
    have h := feedback _ _ (actual (t+1) - actual t) ih prev (gap.symm ▸ next)
    unfold within at *
    grind

/-- Low-level error budget. The maximum number of modified requests
includes the initial outward phase and the detour around the centre. -/
theorem combined_error (j changed : Rat)
    (hj : 0 ≤ j ∧ j ≤ 60) (cost : changed ≤ 74 * 10^12) :
    (1 / 10^5 + 15 / 10^7 * j) + 2 * changed / 10^20 ≤
      1 / 10^5 + 15 / 10^7 * (j + 1) ∧
    1 / 10^5 + 15 / 10^7 * (j + 1) < 1 / 4000 := by
  grind

theorem outward_clearance (t : Rat) :
    (1 + 1 / 10^5 + 3) * t < 5 * 10^8 - 10^4 ∨
    (3 / 4000) * t > 3 / 2 * 10^4 := by
  grind

theorem detour_budget (error : Rat) (he : 0 ≤ error ∧ error ≤ 1 / 4000) :
    999 / 1000 + (error + 8 / 10^8) + 1 / 4000 < 1 ∧
    8 - 999 / 1000 - (error + 8 / 10^8) - 2 ≥ 5 ∧
    11 - 999 / 1000 - (error + 8 / 10^8) > 10 := by
  grind

/-- Controlling both signed coordinate supports suffices even when
different sets of ranks contribute to the two coordinate averages. -/
theorem independent_ranks (cx cy variationX variationY variation cap : Rat)
    (hx : 3 * cx ≤ variationX) (hy : 3 * cy ≤ variationY)
    (xMajor : variationX + variationY / 2 ≤ variation)
    (yMajor : variationY + variationX / 2 ≤ variation)
    (total : variation ≤ 3 * cap) :
    max (cx + cy / 2) (cy + cx / 2) ≤ cap := by
  grind

end Escape
