import Std

/-!
A direct insertion argument for the coordinate ranks used in the
three-rank centre. All lists passed to the displacement bounds have
the same length, including repeated coordinates and fixed padding.
-/

namespace Ranks

def gap (a b : Rat) := max (a-b) (b-a)

def movement : List Rat → List Rat → Rat
  | a :: xs, b :: ys => gap a b + movement xs ys
  | _, _ => 0

def place (x : Rat) : List Rat → List Rat
  | [] => [x]
  | a :: xs => if x ≤ a then x :: a :: xs else a :: place x xs

def sorted : List Rat → List Rat
  | [] => []
  | a :: xs => place a (sorted xs)

def ordered (xs : List Rat) := xs.Pairwise (· ≤ ·)

private theorem place_mem (a z : Rat) (xs : List Rat) :
    z ∈ place a xs ↔ z = a ∨ z ∈ xs := by
  induction xs with
  | nil => simp [place]
  | cons x xs ih =>
    rw [place]
    split <;> simp [ih] <;> grind

private theorem place_ordered (a : Rat) (xs : List Rat) (h : ordered xs) :
    ordered (place a xs) := by
  induction xs with
  | nil => simp [ordered, place]
  | cons x xs ih =>
    obtain ⟨le, ord⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      intro b hb
      simp only [List.mem_cons] at hb
      grind
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih ord⟩
      intro b hb
      rw [place_mem] at hb
      grind

theorem sorted_ordered (xs : List Rat) : ordered (sorted xs) := by
  induction xs with
  | nil => simp [sorted, ordered]
  | cons a xs ih => exact place_ordered _ _ ih

theorem sorted_length (xs : List Rat) : (sorted xs).length = xs.length := by
  have place_length (x : Rat) (l : List Rat) : (place x l).length = l.length + 1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [place]
      split <;> simp [ih]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sorted, place_length, ih]

private theorem place_first (x : Rat) (xs : List Rat) (h : ∀ y ∈ xs, x ≤ y) :
    place x xs = x :: xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [place, ite_eq_left (h a (by simp))]

theorem uncross (a x y b : Rat) (hx : a ≤ x) (hy : y ≤ b) :
    gap a y + gap x b ≤ gap a b + gap x y := by
  unfold gap
  grind

private theorem insert_bound (xs ys : List Rat) (a b : Rat)
    (hx : ordered xs) (hy : ordered ys) (hlen : xs.length = ys.length) :
    movement (place a xs) (place b ys) ≤ gap a b + movement xs ys := by
  induction xs generalizing ys a b with
  | nil =>
    obtain rfl : ys = [] := by simpa using hlen.symm
    simp [place, movement]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨left, sx⟩ := List.pairwise_cons.mp hx
      obtain ⟨right, sy⟩ := List.pairwise_cons.mp hy
      have same : xs.length = ys.length := by simpa using hlen
      rw [place, place]
      split <;> split
      · rw [movement]
        exact Rat.le_refl
      · have h := ih ys x b sx sy same
        rw [place_first _ _ left] at h
        have hu := uncross a x y b (by assumption) (by grind)
        rw [movement, movement]
        grind
      · have h := ih ys a y sx sy same
        rw [place_first _ _ right] at h
        have hu := uncross x a b y (by grind) (by assumption)
        rw [movement, movement]
        grind
      · have h := ih ys a b sx sy same
        rw [movement, movement]
        grind

theorem sorted_contraction (xs ys : List Rat) (hlen : xs.length = ys.length) :
    movement (sorted xs) (sorted ys) ≤ movement xs ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := by simpa using hlen.symm
    simp [sorted, movement]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have same : xs.length = ys.length := by simpa using hlen
      have h := insert_bound _ _ x y (sorted_ordered xs) (sorted_ordered ys)
        (by rw [sorted_length, sorted_length, same])
      rw [sorted, sorted, movement]
      exact Rat.le_trans h (by rw [Rat.add_le_add_left]; exact ih _ same)

private theorem movement_nonnegative (xs ys : List Rat) : 0 ≤ movement xs ys := by
  induction xs generalizing ys with
  | nil => simp [movement]
  | cons x xs ih =>
    cases ys with
    | nil => simp [movement]
    | cons y ys =>
      have h := ih ys
      rw [movement]
      unfold gap
      grind

private theorem drop_bound (xs ys : List Rat) (d : Nat) :
    movement (xs.drop d) (ys.drop d) ≤ movement xs ys := by
  induction d generalizing xs ys with
  | zero => simp
  | succ d ih =>
    cases xs with
    | nil => simp [movement]
    | cons x xs =>
      cases ys with
      | nil => simp [movement]
      | cons y ys =>
        have h := ih xs ys
        rw [List.drop_succ_cons, List.drop_succ_cons, movement]
        unfold gap
        grind

private theorem take_bound (xs ys : List Rat) (same : xs.length = ys.length) (d : Nat) :
    gap (xs.take d).sum (ys.take d).sum ≤ movement xs ys := by
  induction d generalizing xs ys with
  | zero =>
    have := movement_nonnegative xs ys
    simp [gap]
    grind
  | succ d ih =>
    cases xs with
    | nil =>
      obtain rfl : ys = [] := by simpa using same.symm
      simp [movement, gap]
      grind
    | cons x xs =>
      cases ys with
      | nil => simp at same
      | cons y ys =>
        have h := ih xs ys (by simpa using same)
        rw [List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons, movement]
        unfold gap at *
        grind

def centre (xs : List Rat) (d : Nat) := (((sorted xs).drop d).take 3).sum / 3

/-- Three times the movement of any three-rank average is bounded by
the total displacement of the original paired list. -/
theorem rank_bound (xs ys : List Rat) (same : xs.length = ys.length) (d : Nat) :
    3 * gap (centre xs d) (centre ys d) ≤ movement xs ys := by
  have h := take_bound ((sorted xs).drop d) ((sorted ys).drop d)
    (by simp [sorted_length, same]) 3
  have s := Rat.le_trans h
    (Rat.le_trans (drop_bound _ _ d) (sorted_contraction xs ys same))
  unfold centre gap
  unfold gap at s
  grind

private theorem sorted_count (p : Rat → Bool) (xs : List Rat) :
    (sorted xs).countP p = xs.countP p := by
  have place_count (x : Rat) (l : List Rat) :
      (place x l).countP p = (x :: l).countP p := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [place]
      split
      · rfl
      rw [List.countP_cons, ih, List.countP_cons, List.countP_cons, List.countP_cons]
      omega
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sorted, place_count, List.countP_cons, ih, List.countP_cons]

private theorem middle (xs : List Rat) (s i : Nat) (low high : Rat)
    (hs : ordered xs) (size : xs.length = 2*s + 1)
    (many : s + 2 ≤ xs.countP (fun x => decide (low ≤ x ∧ x ≤ high)))
    (l : s ≤ i+1) (r : i ≤ s+1) (hi : i < xs.length) :
    low ≤ xs[i] ∧ xs[i] ≤ high := by
  let p := fun x : Rat => decide (low ≤ x ∧ x ≤ high)
  have decomp : xs.take i ++ xs[i] :: xs.drop (i+1) = xs := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have pass : (xs.take i ++ xs[i] :: xs.drop (i+1)).Pairwise (· ≤ ·) := decomp.symm ▸ hs
  obtain ⟨_, hafter, hbefore⟩ := List.pairwise_append.mp pass
  have before (x) (hx : x ∈ xs.take i) : x ≤ xs[i] :=
    hbefore x hx _ List.mem_cons_self
  have after := (List.pairwise_cons.mp hafter).1
  have count : s+2 ≤ (xs.take i ++ xs[i] :: xs.drop (i+1)).countP p := by
    rw [decomp]
    exact many
  rw [List.countP_append, List.countP_cons] at count
  constructor
  · apply Classical.byContradiction
    intro h
    have vanish : (xs.take i).countP p = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have := before x hx
      simp only [p, decide_eq_true_eq]
      grind
    have skip : ¬ p xs[i] = true := by simp [p, h]
    rw [ite_eq_right skip, vanish] at count
    have bound := List.countP_le_length (p := p) (l := xs.drop (i+1))
    rw [List.length_drop] at bound
    omega
  · apply Classical.byContradiction
    intro h
    have vanish : (xs.drop (i+1)).countP p = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have := after x hx
      simp only [p, decide_eq_true_eq]
      grind
    have skip : ¬ p xs[i] = true := by simp [p, h]
    rw [ite_eq_right skip, vanish] at count
    have bound := List.countP_le_length (p := p) (l := xs.take i)
    rw [List.length_take] at bound
    omega

/-- In a list of 2s+1 entries, s+2 in an interval suffice to put
the average of the middle three ranks in the same interval. -/
theorem centre_inside (xs : List Rat) (s : Nat) (low high : Rat)
    (size : xs.length = 2*s + 1)
    (many : s + 2 ≤ xs.countP (fun x => decide (low ≤ x ∧ x ≤ high))) :
    low ≤ centre xs (s-1) ∧ centre xs (s-1) ≤ high := by
  have total := List.countP_le_length
    (p := fun x : Rat => decide (low ≤ x ∧ x ≤ high)) (l := xs)
  have pos : 1 ≤ s := by omega
  have length := (sorted_length xs).trans size
  have counted : s+2 ≤ (sorted xs).countP (fun x => decide (low ≤ x ∧ x ≤ high)) := by
    rw [sorted_count]
    exact many
  have before := middle _ s (s-1) low high (sorted_ordered xs) length counted
    (by omega) (by omega) (by omega)
  have atMiddle := middle _ s s low high (sorted_ordered xs) length counted
    (by omega) (by omega) (by omega)
  have after := middle _ s (s+1) low high (sorted_ordered xs) length counted
    (by omega) (by omega) (by omega)
  unfold centre
  rw [List.drop_eq_getElem_cons (show s-1 < (sorted xs).length by omega),
    show s-1+1 = s by omega,
    List.drop_eq_getElem_cons (show s < (sorted xs).length by omega),
    List.drop_eq_getElem_cons (show s+1 < (sorted xs).length by omega)]
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
  grind

end Ranks
