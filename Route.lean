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
    (prior : within error (5 / 4)) (pace : within increment (9 / 16))
    (response : tracks (error + increment) movement) :
    within (error + increment - movement) (5 / 4) := by
  unfold within at *
  unfold tracks at response
  grind

/-- Each waypoint may depend on preceding moves. No advance knowledge
of future motion errors is needed. -/
theorem track_route (reference actual : Nat → Rat) (start : reference 0 = actual 0)
    (pace : ∀ t, within (reference (t+1) - reference t) (9 / 16))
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

theorem final_error (r target actual : Rat) (hr : 10 ≤ r)
    (box : within (target - r) (r / 8)) (tracked : within (target - actual) (5 / 4)) :
    within (actual - r) (r / 4) := by
  unfold within at *
  grind

theorem excursion (r waypoint endpoint position : Rat) (hr : 10 ≤ r)
    (segment : 0 ≤ waypoint ∧ waypoint ≤ 9 / 8 * r)
    (tracked : within (waypoint - endpoint) (5 / 4))
    (child : within (position - endpoint) 2) :
    -13 / 4 ≤ position ∧ position ≤ 2 * r := by
  unfold within at *
  grind

/-- If a slow label is close at a child boundary then the recorded
location is in the tube around the segment. -/
theorem tube (initial current actual waypoint : Rat)
    (slow : within (initial - current) 1) (close : within (current - actual) 10)
    (tracked : within (actual - waypoint) (5 / 4)) :
    within (initial - waypoint) 13 := by
  unfold within at *
  grind

/-- Numerical proof of the separation bound used in the angular estimate.
The slope in absolute value is at most 9/7. -/
theorem angular_strip (offset lateral slope : Rat) (ho : within offset (13 + 1 / 16))
    (hl : within lateral (13 + 1 / 16)) (hs : within slope (9 / 7)) :
    within (lateral - slope * offset) 30 := by
  unfold within at *
  rcases (show 0 ≤ offset ∨ offset ≤ 0 from Rat.le_total) with pos | neg
  · have up := Rat.mul_le_mul_of_nonneg_right hs.2 pos
    have low := Rat.mul_le_mul_of_nonneg_right hs.1 pos
    grind
  · have hn : 0 ≤ -offset := by grind
    have up := Rat.mul_le_mul_of_nonneg_right hs.2 hn
    have low := Rat.mul_le_mul_of_nonneg_right hs.1 hn
    grind

def charge (a d : Rat) := if d ≤ a then 1 else a / d

theorem charge_shift (a b d d' : Rat) (ha : 0 < a) (hab : a ≤ b) (h : d' - d ≤ b - a) :
    charge a d ≤ charge b d' := by
  unfold charge
  by_cases hd : d ≤ a
  · rw [ite_eq_left hd, ite_eq_left (show d' ≤ b by grind)]
    grind
  rw [ite_eq_right hd]
  have dp : 0 < d := by grind
  have eq : a / d * d = a := Rat.div_mul_cancel (by grind)
  have top : a / d ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) dp
  have bot : 0 ≤ a / d := Rat.le_of_mul_le_mul_right (by grind) dp
  split
  · exact top
  · have dp' : 0 < d' := by grind
    apply Rat.le_of_mul_le_mul_right _ dp'
    rw [Rat.div_mul_cancel (show d' ≠ 0 by grind)]
    have h₁ := Rat.mul_le_mul_of_nonneg_left h bot
    have h₂ := Rat.mul_le_mul_of_nonneg_right top (show 0 ≤ b - a by grind)
    grind

theorem endpoint_transfer (d d' : Rat) (h : d' - d ≤ 1 + 5 / 4) :
    charge 20 d ≤ charge 23 d' := charge_shift _ _ _ _ (by grind) (by grind) (by grind)

theorem cell_transfer (d d' : Rat) (h : d' - d ≤ 1 / 16) :
    charge 23 d ≤ charge 24 d' := charge_shift _ _ _ _ (by grind) (by grind) (by grind)

theorem entry_transfer (d d' : Rat) (h : d' - d ≤ 10) :
    charge 20 d ≤ charge 100 d' := charge_shift _ _ _ _ (by grind) (by grind) (by grind)

structure Trial where
  tubeCount : Rat
  endpointCharge : Rat

def viable (M : Rat) (t : Trial) : Prop :=
  t.tubeCount ≤ M / 2 ∧ t.endpointCharge ≤ 5 / 1000 * M

/-- Finite form of the averaging step. Charges and counts are nonnegative.
The geometry of the two mean bounds is separate. -/
theorem choose_route (trials : List Trial) (M : Rat) (positive : 0 < M)
    (nonempty : 0 < trials.length)
    (nonnegative : ∀ t ∈ trials, 0 ≤ t.tubeCount ∧ 0 ≤ t.endpointCharge)
    (tubeMean : (trials.map Trial.tubeCount).sum ≤ 16 / 100 * (trials.length * M))
    (endMean : (trials.map Trial.endpointCharge).sum ≤ 384 / 1000000 * (trials.length * M)) :
    ∃ t ∈ trials, viable M t := by
  apply Classical.byContradiction
  intro bad
  suffices ∀ l : List Trial, (∀ t ∈ l, t ∈ trials) →
      l.length * M ≤
        2 * (l.map Trial.tubeCount).sum + 200 * (l.map Trial.endpointCharge).sum by
    have h := this trials (by simp)
    have hlen : (0 : Rat) < trials.length := by exact_mod_cast nonempty
    have hpos := Rat.mul_lt_mul_of_pos_left positive hlen
    grind
  intro l
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    intro sub
    have mem := sub a (by simp)
    have nn := nonnegative a mem
    have badHere : ¬ viable M a := fun h => bad ⟨a, mem, h⟩
    have pointwise : M ≤ 2 * a.tubeCount + 200 * a.endpointCharge := by
      unfold viable at badHere
      grind
    have tail := ih (by intro x hx; exact sub x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Rat.natCast_add]
    grind

theorem population (M fast count charge : Rat) (hM : 0 ≤ M)
    (hfast : fast ≤ 45 / 10000 * M)
    (ok : viable M ⟨count, charge⟩) :
    count + fast ≤ M ∧ charge + fast ≤ 1 / 100 * M := by
  simp [viable] at ok
  grind

end Escape
