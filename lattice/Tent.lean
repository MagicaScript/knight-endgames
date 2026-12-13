import Angel

/- The endpoints of a unit grid segment need not be integers. This lets
   the deposit estimate hold for every translate of a rectangular window. -/

namespace LatticeEscape
open Angel

abbrev Point := Rat × Rat

def interval (a : Rat) : Nat → List Rat
  | 0 => []
  | n+1 => a :: interval (a+1) n

def gate (t : Rat) : Rat := max 0 t - max 0 (t-1)

def tent (t : Rat) : Rat := gate (t+2) - gate (t-1)

theorem tent_bounds (t : Rat) : 0 ≤ tent t ∧ tent t ≤ 1 := by
  unfold tent gate
  grind

theorem flat_top (x : Rat) (left : -1 ≤ x) (right : x ≤ 1) : tent x = 1 := by
  unfold tent gate
  grind

theorem support (x : Rat) (h : 0 < tent x) : -2 < x ∧ x < 2 := by
  unfold tent gate at h
  grind

def delta (x y : Rat) : Rat := max (x-y) (y-x)

def rise (x y t : Rat) := max 0 (tent (y-t) - tent (x-t))

private theorem gate_mono {x y : Rat} (h : x ≤ y) : gate x ≤ gate y := by
  unfold gate
  grind

private def bound (x y l : Rat) :=
  max 0 (y-l) - max 0 (x-l)

private theorem basic_sum (x y l : Rat) (n : Nat) (h : x ≤ y) :
    total (interval l n) (fun t => gate (y-t) - gate (x-t)) ≤ bound x y l := by
  induction n generalizing l with
  | zero =>
    simp [total,interval,bound]
    grind
  | succ n ih =>
    have prev := ih (l+1)
    change (gate (y-l) - gate (x-l)) + total (interval (l+1) n)
      (fun t => gate (y-t) - gate (x-t)) ≤ bound x y l
    unfold bound at *
    simp only [gate] at *
    grind

private theorem positive_sum (x y l : Rat) (n : Nat) (h : x ≤ y) :
    total (interval l n) (fun t => gate (y-t) - gate (x-t)) ≤ y-x := by
  have upper := basic_sum x y l n h
  unfold bound at upper
  grind

theorem mass (x l : Rat) (n : Nat) :
    total (interval l n) (fun t => tent (x-t)) ≤ 3 := by
  have eq : (fun t => tent (x-t)) = (fun t => gate (x+2-t) - gate (x-1-t)) := by
    funext t
    unfold tent
    congr 2 <;> grind
  rw [eq]
  have upper := positive_sum (x-1) (x+2) l n (by grind)
  grind

theorem variation (x y l : Rat) (n : Nat) :
    total (interval l n) (rise x y) ≤ delta x y := by
  by_cases h : x ≤ y
  · have est := positive_sum (x+2) (y+2) l n (by grind)
    apply Rat.le_trans _ (Rat.le_trans est (by unfold delta; grind))
    apply total_mono
    intro t _
    have lo := gate_mono (show x-t-1 ≤ y-t-1 by grind)
    have hi := gate_mono (show x-t+2 ≤ y-t+2 by grind)
    have ex : x+2-t = x-t+2 := by grind
    have ey : y+2-t = y-t+2 := by grind
    rw [ex,ey]
    unfold rise tent
    grind
  have est := positive_sum (y-1) (x-1) l n (by grind)
  apply Rat.le_trans _ (Rat.le_trans est (by unfold delta; grind))
  apply total_mono
  intro t _
  have lo := gate_mono (show y-t-1 ≤ x-t-1 by grind)
  have hi := gate_mono (show y-t+2 ≤ x-t+2 by grind)
  have ex : x-1-t = x-t-1 := by grind
  have ey : y-1-t = y-t-1 := by grind
  rw [ex,ey]
  unfold rise tent
  grind


def box (xs ys : List Rat) : List Point := xs.flatMap (fun x => ys.map (fun y => (x,y)))

def load (x z : Point) := tent (x.1-z.1) * tent (x.2-z.2)

def travel (x y : Point) := delta x.1 y.1 + delta x.2 y.2

private theorem nonnegative (xs : List Rat) (f : Rat → Rat) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total xs f := by
  have a := total_mono xs (fun _ => 0) f (fun x _ => h x)
  rw [total_const] at a
  simpa using a

private theorem separate (xs ys : List Rat) (u v : Rat → Rat) :
    total (box xs ys) (fun z => u z.1 * v z.2) = total xs u * total ys v := by
  induction xs with
  | nil => simp [box,total]
  | cons x rest ih =>
    have head := total_mul ys (u x) v
    simp only [box,total,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.map_cons,List.sum_cons] at ih head ⊢
    rw [ih, head]
    grind

private theorem box_bound (xs ys : List Rat) (u v : Rat → Rat) (a b : Rat)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (hx : total xs u ≤ a) (hy : total ys v ≤ b) :
    total (box xs ys) (fun z => u z.1 * v z.2) ≤ a*b := by
  rw [separate]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx (nonnegative ys v hv))
      (Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans (nonnegative xs u hu) hx))

private theorem product (x y z : Point) :
    max 0 (load y z - load x z) ≤
      rise x.1 y.1 z.1 * tent (y.2-z.2) + tent (x.1-z.1) * rise x.2 y.2 z.2 := by
  have a := (tent_bounds (y.2-z.2)).1
  have b := (tent_bounds (x.1-z.1)).1
  have c : 0 ≤ rise x.1 y.1 z.1 := by unfold rise; grind
  have d : 0 ≤ rise x.2 y.2 z.2 := by unfold rise; grind
  have e : tent (y.1-z.1) - tent (x.1-z.1) ≤ rise x.1 y.1 z.1 := by unfold rise; grind
  have f : tent (y.2-z.2) - tent (x.2-z.2) ≤ rise x.2 y.2 z.2 := by unfold rise; grind
  have u := Rat.mul_nonneg c a
  have v := Rat.mul_nonneg b d
  have i := Rat.mul_le_mul_of_nonneg_right e a
  have j := Rat.mul_le_mul_of_nonneg_left f b
  unfold load
  grind

/-- The load from one label has positive variation bounded by 3 times
    its Manhattan displacement, uniformly in the rectangle. -/
theorem one_label (p q : Point) (a b : Rat) (m n : Nat) :
    total (box (interval a m) (interval b n)) (fun z => max 0 (load q z-load p z))
      ≤ 3 * travel p q := by
  let cells := box (interval a m) (interval b n)
  have x := box_bound (interval a m) (interval b n) (rise p.1 q.1) (fun t => tent (q.2-t)) _ _
    (by intro t; unfold rise; grind) (fun t => (tent_bounds (q.2-t)).1)
    (variation p.1 q.1 a m) (mass q.2 b n)
  have y := box_bound (interval a m) (interval b n) (fun t => tent (p.1-t)) (rise p.2 q.2) _ _
    (fun t => (tent_bounds (p.1-t)).1) (by intro t; unfold rise; grind)
    (mass p.1 a m) (variation p.2 q.2 b n)
  have estimate := total_mono cells
    (fun z => max 0 (load q z-load p z))
    (fun z => rise p.1 q.1 z.1 * tent (q.2-z.2) + tent (p.1-z.1) * rise p.2 q.2 z.2)
    (fun z _ => product p q z)
  rw [total_add] at estimate
  unfold cells at estimate
  unfold travel
  grind


def field {α : Type} (labels : List α) (state : α → Point) (z : Point) :=
  total labels (fun i => load (state i) z)

private theorem aggregate {α : Type} (labels : List α) (p q : α → Point) (z : Point) :
    max 0 (field labels q z - field labels p z) ≤
      total labels (fun i => max 0 (load (q i) z-load (p i) z)) := by
  let change := fun i => max 0 (load (q i) z-load (p i) z)
  have pos := total_mono labels (fun _ => 0) change (by intro i _; unfold change; grind)
  have diff := total_mono labels (fun i => load (q i) z-load (p i) z) change
    (by intro i _; unfold change; grind)
  rw [total_sub] at diff
  rw [total_const] at pos
  unfold field
  unfold change at pos diff
  grind

/-- Finite movers and any finite set of stationary labels. The estimate
    gives a strict fractional budget even when all the motion is local. -/
theorem budget {α : Type} (labels : List α) (p q : α → Point)
    (a b : Rat) (m n : Nat) (small : total labels (fun i => travel (p i) (q i)) ≤ 600/99) :
    total (box (interval a m) (interval b n))
      (fun z => max 0 (field labels q z - field labels p z)) < 38 * (49/100) := by
  let cells := box (interval a m) (interval b n)
  let change := fun i z => max 0 (load (q i) z-load (p i) z)
  have per (i) (_ : i ∈ labels) : total cells (change i) ≤ 3 * travel (p i) (q i) :=
    one_label (p i) (q i) a b m n
  have h := total_mono labels _ _ per
  rw [total_mul, ← exchange] at h
  have combined := total_mono cells (fun z => max 0 (field labels q z - field labels p z))
    (fun z => total labels (fun i => change i z)) (fun z _ => aggregate labels p q z)
  change total cells _ < _
  grind

private theorem rise_bound (x y t : Rat) : rise x y t ≤ delta x y := by
  unfold rise delta tent gate
  grind

private theorem one_cell (p q z : Point) : load q z - load p z ≤ travel p q := by
  have prod := product p q z
  have x := rise_bound p.1 q.1 z.1
  have y := rise_bound p.2 q.2 z.2
  have u := Rat.mul_le_mul_of_nonneg_left (tent_bounds (q.2-z.2)).2
    (show 0 ≤ rise p.1 q.1 z.1 by unfold rise; grind)
  have v := Rat.mul_le_mul_of_nonneg_right (tent_bounds (p.1-z.1)).2
    (show 0 ≤ rise p.2 q.2 z.2 by unfold rise; grind)
  unfold travel
  grind

theorem detection {α : Type} (labels : List α) (p q : α → Point) (z : Point)
    (small : total labels (fun i => travel (p i) (q i)) ≤ 600/99)
    (before : field labels p z < 4 + 38) :
    field labels q z < 97/2 := by
  have h := total_mono labels (fun i => load (q i) z - load (p i) z)
    (fun i => travel (p i) (q i)) (fun i _ => one_cell (p i) (q i) z)
  rw [total_sub] at h
  unfold field at *
  grind

theorem avoids_shortcut (earlier later length mass oldMass saved turns : Rat)
    (descent : later ≤ earlier) (latest : later = score length mass)
    (increase : mass ≤ oldMass + turns * (49/100)) (elapsed : 0 < turns)
    (traversed : turns ≤ saved) :
    score (length-saved) oldMass < earlier := by
  unfold score at *
  grind

#print axioms budget
#print axioms detection
#print axioms avoids_shortcut


def near (p z : Point) : Bool := decide (delta p.1 z.1 ≤ 1012/1000 ∧ delta p.2 z.2 ≤ 1012/1000)

private theorem raised (p z : Point) (h : near p z = true) : 97/100 ≤ load p z := by
  simp only [near,delta] at h
  have a : 988/1000 ≤ tent (p.1-z.1) := by unfold tent gate; grind
  have b : 988/1000 ≤ tent (p.2-z.2) := by unfold tent gate; grind
  have l := Rat.mul_le_mul_of_nonneg_right a (tent_bounds (p.2-z.2)).1
  have r := Rat.mul_le_mul_of_nonneg_left b (show (0:Rat) ≤ 988/1000 by grind)
  unfold load
  grind

private theorem floor_bound {α : Type} (labels : List α) (q : α → Point) (z : Point) :
    ((labels.filter (fun i => near (q i) z)).length : Rat) * (97/100) ≤ field labels q z := by
  unfold field total
  induction labels with
  | nil => simp
  | cons i rest ih =>
    by_cases h : near (q i) z = true
    · have lo := raised (q i) z h
      simp [h,Rat.natCast_add]
      grind
    have lo : 0 ≤ load (q i) z :=
      Rat.mul_nonneg (tent_bounds ((q i).1-z.1)).1 (tent_bounds ((q i).2-z.2)).1
    simp [h]
    grind

/-- At each completed substep the new load allows at most 49 labels
    within the detection square of the current target. -/
theorem population {α : Type} (labels : List α) (p q : α → Point) (z : Point)
    (motion : total labels (fun i => travel (p i) (q i)) ≤ 600/99)
    (start : field labels p z < 4 + 38) :
    (labels.filter (fun i => near (q i) z)).length ≤ 49 := by
  have lo := floor_bound labels q z
  have hi := detection labels p q z motion start
  apply Nat.le_of_lt_succ
  have bound : ((labels.filter (fun i => near (q i) z)).length : Rat) < 50 := by grind
  exact_mod_cast bound

#print axioms population


/-- The displacement errors are expressed in units of a child step.
    The final four levels share one budget. -/
theorem error_budget :
    (1/100000 : Rat) + 2*71000/400000000 +
      2*441000/2000000000 + 4*2*5700/30000000 < 3/1000 := by decide +kernel

theorem transverse_first (t motion transverse : Rat)
    (time : 0 ≤ t) (upper : motion ≤ 993/1000*t)
    (floor : motion ≥ (1-3/1000)*t-5 + transverse/6)
    (travel : transverse ≥ 40-5-(3/1000)*t) : False := by grind

theorem transverse_third (t motion transverse : Rat)
    (time : 0 ≤ t) (upper : motion ≤ 993/1000*t)
    (floor : motion ≥ (1-3/1000)*t-15/2 + transverse/9)
    (travel : transverse ≥ 80-15/2-(3/1000)*t) : False := by grind

theorem tracking (gap move : Rat)
    (positive : 0 ≤ gap) (progress : 99/100 ≤ move ∧ move ≤ 101/100) :
    max (gap-move) (move-gap) ≤ max (101/100) (gap-99/100) := by grind

theorem range_test (near gap : Rat)
    (range : near ≤ 10) (history : gap ≤ 990 + 101/100) :
    (near+gap)/990 ≤ 1012/1000 := by grind

#print axioms transverse_third

end LatticeEscape
