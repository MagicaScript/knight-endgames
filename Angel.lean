import Std

/-!
Fractional border-curve comparisons and the field used to guide the
defending king. The geometric extension and shortcut operations on
curves are used through their numerical consequences.
-/

namespace Angel

def score (length mass : Rat) := length - 2 * mass

def preferred (length mass otherLength otherMass : Rat) : Prop :=
  score length mass < score otherLength otherMass ∨
  (score length mass = score otherLength otherMass ∧ otherMass ≤ mass)

/-- An extension would add the weight of its right cell. -/
theorem extension (length mass weight : Rat)
    (optimal : preferred length mass (length + 2) (mass + weight)) :
    weight < 1 := by
  unfold preferred score at optimal
  grind

/-- Shortcut comparison between updates i and t, including i = 0.
The shortcut is admissible at i and contains the final left set at t. -/
theorem shortcut (earlier later length mass oldMass saved turns : Rat)
    (descent : later ≤ earlier)
    (laterScore : later = score length mass)
    (changed : mass ≤ oldMass + turns / 4)
    (positive : 0 < turns)
    (traversed : turns ≤ saved) :
    score (length - saved) oldMass < earlier := by
  unfold score at *
  grind

theorem deposited_dominates (weight field : Nat → Rat)
    (start : field 0 ≤ weight 0)
    (deposit : ∀ t, weight (t+1) = weight t + max 0 (field (t+1) - field t))
    (t : Nat) : field t ≤ weight t := by
  induction t with
  | zero => exact start
  | succ t ih =>
    have h := deposit t
    grind

def clip (a : Rat) := max 0 (min 1 a)

theorem clip_bounds (a : Rat) : 0 ≤ clip a ∧ clip a ≤ 1 := by
  unfold clip
  grind

theorem clip_change (a b cost : Rat) (nonneg : 0 ≤ cost) (bound : b-a ≤ cost) :
    clip b - clip a ≤ cost := by
  unfold clip
  grind

private theorem unit_product (a b : Rat) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a*b ∧ a*b ≤ 1 := by
  exact ⟨Rat.mul_nonneg ha.1 hb.1,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb.2 ha.1) (by grind)⟩

private theorem bounded_difference (a b c d limit : Rat)
    (left : 0 ≤ c ∧ c ≤ 1) (right : 0 ≤ d ∧ d ≤ 1)
    (diff : a - b ≤ limit) (nn : 0 ≤ limit) :
    a*c*d - b*c*d ≤ limit := by
  have h := unit_product _ _ left right
  have h₁ := Rat.mul_le_mul_of_nonneg_right diff h.1
  have h₂ := Rat.mul_le_mul_of_nonneg_left h.2 nn
  grind

/-- Telescope changes in the visibility, ramp, and spatial factors. -/
theorem product_change (a b c u v w da db dc : Rat)
    (ha : a-u ≤ da) (hb : b-v ≤ db) (hc : c-w ≤ dc)
    (na : 0 ≤ da) (nb : 0 ≤ db) (nc : 0 ≤ dc) :
    clip a * clip b * clip c - clip u * clip v * clip w ≤ da + db + dc := by
  have h₁ := bounded_difference _ _ _ _ _ (clip_bounds b) (clip_bounds c)
    (clip_change _ _ _ na ha) na
  have h₂ := bounded_difference _ _ _ _ _ (clip_bounds u) (clip_bounds c)
    (clip_change _ _ _ nb hb) nb
  have h₃ := bounded_difference _ _ _ _ _ (clip_bounds u) (clip_bounds v)
    (clip_change _ _ _ nc hc) nc
  grind

def total {α : Type} (items : List α) (f : α → Rat) := (items.map f).sum

theorem total_add {α : Type} (items : List α) (f g : α → Rat) :
    total items (fun a => f a + g a) = total items f + total items g := by
  unfold total
  induction items with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem total_const {α : Type} (items : List α) (c : Rat) :
    total items (fun _ => c) = items.length * c := by
  unfold total
  induction items with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    grind

theorem total_mono {α : Type} (items : List α) (f g : α → Rat)
    (h : ∀ a ∈ items, f a ≤ g a) : total items f ≤ total items g := by
  unfold total
  induction items with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (by intro b hb; exact h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    grind

theorem total_sub {α : Type} (items : List α) (f g : α → Rat) :
    total items (fun a => f a - g a) = total items f - total items g := by
  unfold total
  induction items with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem total_mul {α : Type} (items : List α) (c : Rat) (f : α → Rat) :
    total items (fun a => c * f a) = c * total items f := by
  unfold total
  induction items with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem exchange {α β : Type} (labels : List α) (cells : List β) (f : α → β → Rat) :
    total cells (fun z => total labels (fun i => f i z)) =
      total labels (fun i => total cells (f i)) := by
  induction labels with
  | nil =>
    have zero := total_const cells 0
    simpa [total] using zero
  | cons i l ih =>
    have split : (fun z => total (i :: l) (fun j => f j z)) =
        (fun z => f i z + total l (fun j => f j z)) := by
      funext z
      simp [total]
    rw [split, total_add, ih]
    simp [total]

theorem sparse_bound {β : Type} (cells : List β) (a b : β → Rat) (d : Rat)
    (change : ∀ z ∈ cells, a z - b z ≤ d) (old : ∀ z ∈ cells, 0 ≤ b z)
    (small : (cells.filter (fun z => decide (0 < a z))).length ≤ 22500)
    (nn : 0 ≤ d) :
    total cells (fun z => max 0 (a z - b z)) ≤ 22500 * d := by
  suffices total cells (fun z => max 0 (a z - b z)) ≤
      (cells.filter (fun z => decide (0 < a z))).length * d by
    have lim : ((cells.filter (fun z => decide (0 < a z))).length : Rat) ≤ 22500 :=
      by exact_mod_cast small
    exact Rat.le_trans this (Rat.mul_le_mul_of_nonneg_right lim nn)
  clear small
  unfold total
  induction cells with
  | nil => simp
  | cons z l ih =>
    have h₁ := change z (by simp)
    have h₂ := old z (by simp)
    have h₃ := ih (by intro w hw; exact change w (by simp [hw]))
      (by intro w hw; exact old w (by simp [hw]))
    by_cases h : 0 < a z
    · simp [h, Rat.natCast_add]
      grind
    · simp [h]
      grind

theorem field_budget {α β : Type} (labels : List α) (cells : List β)
    (new old : α → β → Rat) (cost : α → Rat)
    (prior : ∀ i ∈ labels, ∀ z ∈ cells, 0 ≤ old i z)
    (sparse : ∀ i ∈ labels, (cells.filter (fun z => decide (0 < new i z))).length ≤ 22500)
    (change : ∀ i ∈ labels, ∀ z ∈ cells, new i z - old i z ≤ cost i)
    (nn : ∀ i ∈ labels, 0 ≤ cost i)
    (budget : total labels cost ≤ 1/1000 + 100 + 9/2) :
    total cells (fun z => max 0
      (total labels (fun i => new i z) - total labels (fun i => old i z))) < 10^18/4 := by
  let delta := fun i z => max 0 (new i z - old i z)
  have labelBound (i) (hi : i ∈ labels) : total cells (delta i) ≤ 22500 * cost i :=
    sparse_bound cells _ _ _ (change i hi) (prior i hi) (sparse i hi) (nn i hi)
  have h := total_mono labels _ _ labelBound
  rw [total_mul, ← exchange] at h
  suffices total cells (fun z => max 0
      (total labels (fun i => new i z) - total labels (fun i => old i z))) ≤
      total cells (fun z => total labels (fun i => delta i z)) by grind
  apply total_mono
  intro z _
  have nonnegative := total_mono labels (fun _ => 0) (fun i => delta i z) (by
    intro i _
    unfold delta
    grind)
  have bound := total_mono labels (fun i => new i z - old i z) (fun i => delta i z) (by
    intro i _
    unfold delta
    grind)
  rw [total_sub] at bound
  rw [total_const] at nonnegative
  grind

theorem detector (t d prior actual error movement : Rat)
    (turn : 1 ≤ t) (distance : d ≤ 61 + 9/2 * (t-1) + prior + t/2)
    (triangle : prior ≤ actual + error + movement)
    (close : actual ≤ 10) (tracked : error ≤ 5/4) (motion : movement ≤ 9/2) :
    prior < 17 ∧ d ≤ 100*t := by
  grind

end Angel

namespace GridCount

open Angel

abbrev Cell := Int × Int

/-- Replace distance zero by one. This only changes the contribution
of a cell occupied by a white piece, which is illegal for Black. -/
def distance (w x : Cell) : Nat :=
  max 1 (max (x.1 - w.1).natAbs (x.2 - w.2).natAbs)

private theorem positive (w x : Cell) : 0 < distance w x := by
  unfold distance
  omega

/-- Half-open sides give the 8k usual shell slots. One extra slot
accounts for the centre when k = 1. -/
private def index (w x : Cell) (k : Nat) : Nat :=
  let a := x.1 - w.1
  let b := x.2 - w.2
  let r := (k : Int)
  (if b = r ∧ a < r then a+r
   else if a = r ∧ b > -r then 3*r-b
   else if b = -r ∧ a > -r then 5*r-a
   else if a = -r ∧ b < r then 7*r+b
   else 8*r).toNat

private def decode (w : Cell) (k i : Nat) : Cell :=
  let r := (k : Int)
  let c := (i : Int)
  if c < 2*r then (w.1+c-r, w.2+r)
  else if c < 4*r then (w.1+r, w.2+3*r-c)
  else if c < 6*r then (w.1+5*r-c,w.2-r)
  else if c < 8*r then (w.1-r,w.2+c-7*r)
  else w

private theorem decode_index (w x : Cell) (k : Nat) (hx : distance w x = k) :
    decode w k (index w x k) = x := by
  unfold distance at hx
  simp only [index]
  repeat' split
  all_goals
    simp only [decode]
    repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    apply Prod.ext <;> omega

private theorem shell_injective (w x y : Cell) (k : Nat)
    (hx : distance w x = k) (hy : distance w y = k)
    (h : index w x k = index w y k) : x = y := by
  have a := decode_index w x k hx
  rw [h, decode_index w y k hy] at a
  exact a.symm

theorem shell_count (w : Cell) (k : Nat) (l : List Cell) (nd : l.Nodup)
    (shell : ∀ x ∈ l, distance w x = k) : l.length ≤ 9*k := by
  let f := fun x => index w x k
  have unique : (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨notIn, rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih rest (by intro y hy; exact shell y (by simp [hy]))⟩
      intro hit
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hit
      have he := shell_injective w y x k (shell y (by simp [hy])) (shell x (by simp)) eq
      exact notIn (he ▸ hy)
  have sub : l.map f ⊆ List.range (9*k) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    have h := shell x hx
    unfold distance at h
    rw [List.mem_range]
    simp only [f, index]
    repeat' split
    all_goals omega
  simpa using unique.length_le_of_subset sub

def charge (K : Nat) (w x : Cell) : Rat := (K : Rat) / distance w x

def truncated (K R : Nat) (w x : Cell) : Rat :=
  if distance w x ≤ R then charge K w x else 0

private theorem shell_sum (K k : Nat) (w : Cell) (l : List Cell) (nd : l.Nodup) :
    total l (fun x => if distance w x = k+1 then charge K w x else 0) ≤ 9 * (K : Rat) := by
  let ring := l.filter (fun x => decide (distance w x = k+1))
  have count := shell_count w (k+1) ring (List.Pairwise.sublist (List.filter_sublist) nd) (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have bound : (ring.length : Rat) ≤ 9 * ((k : Rat)+1) := by exact_mod_cast count
  have collected : total l (fun x => if distance w x = k+1 then charge K w x else 0) =
      ring.length * ((K : Rat) / (k+1)) := by
    clear count bound
    unfold ring total
    clear nd
    induction l with
    | nil => simp
    | cons x xs ih =>
      by_cases h : distance w x = k+1
      · simp only [List.map_cons, List.sum_cons, ite_eq_left h, ih]
        rw [show charge K w x = (K : Rat) / (k+1) by simp [charge, h, Rat.natCast_add]]
        simp [h, Rat.natCast_add]
        grind
      simp [h, ih]
      grind
  rw [collected]
  have pk : 0 < (k : Rat)+1 := by exact_mod_cast Nat.zero_lt_succ k
  have mul : (K : Rat) / (k+1) * (k+1) = K := Rat.div_mul_cancel (by grind)
  have nz : (0 : Rat) ≤ K := by exact_mod_cast Nat.zero_le K
  have hdiv : 0 ≤ (K : Rat) / (k+1) := Rat.le_of_mul_le_mul_right (by grind) pk
  have h := Rat.mul_le_mul_of_nonneg_right bound hdiv
  grind

theorem label_sum (K R : Nat) (w : Cell) (l : List Cell) (nd : l.Nodup) :
    total l (truncated K R w) ≤ 9 * (K : Rat) * R := by
  induction R with
  | zero =>
    have f : truncated K 0 w = fun _ => 0 := by
      funext x
      unfold truncated
      exact ite_eq_right (by have := positive w x; omega)
    rw [f, total_const]
    grind
  | succ R ih =>
    have f : truncated K (R+1) w = fun x =>
        truncated K R w x + if distance w x = R+1 then charge K w x else 0 := by
      funext x
      unfold truncated
      grind
    rw [f, total_add, Rat.natCast_add]
    have h := shell_sum K R w l nd
    grind

def clear (K : Nat) (labels : List Cell) (x : Cell) : Prop :=
  (∀ w ∈ labels, 100*K < distance w x) ∧ total labels (fun w => charge K w x) ≤ 1

private theorem charge_identity (K : Nat) (w x : Cell) :
    0 ≤ charge K w x ∧ charge K w x * distance w x = K := by
  have p : (0 : Rat) < distance w x := by exact_mod_cast positive w x
  have h : charge K w x * distance w x = K := Rat.div_mul_cancel (by grind)
  have nn : (0 : Rat) ≤ K := by exact_mod_cast Nat.zero_le K
  exact ⟨Rat.le_of_mul_le_mul_right (by grind) p, h⟩

private theorem tail (K P : Nat) (w x : Cell) :
    2 * (P : Rat) * (charge K w x - truncated K (2*K*P) w x) ≤ 1 := by
  have p : (0 : Rat) < distance w x := by exact_mod_cast positive w x
  have h := (charge_identity K w x).2
  unfold truncated
  split
  · grind
  · have d : (2 : Rat) * K * P ≤ distance w x := by
      have he : 2*K*P ≤ distance w x := by omega
      exact_mod_cast he
    apply Rat.le_of_mul_le_mul_right _ p
    grind

private theorem total_at_least {α : Type} (l : List α) (f : α → Rat)
    (nn : ∀ a, 0 ≤ f a) (x : α) (mem : x ∈ l) : f x ≤ total l f := by
  unfold total
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with same | rest
    · have h := total_mono l (fun _ => 0) f (by intro z _; exact nn z)
      rw [total_const] at h
      unfold total at h
      grind
    have h := ih rest
    have := nn a
    grind

private theorem charge_near (K R : Nat) (w x : Cell) (h : distance w x ≤ 100*K)
    (cutoff : 100*K ≤ R) :
    1/100 ≤ truncated K R w x := by
  have p : (0 : Rat) < distance w x := by exact_mod_cast positive w x
  have d : (distance w x : Rat) ≤ 100*K := by exact_mod_cast h
  have h' := (charge_identity K w x).2
  unfold truncated
  rw [ite_eq_left (show distance w x ≤ R by omega)]
  apply Rat.le_of_mul_le_mul_right _ p
  grind

private theorem failure (K : Nat) (labels : List Cell) (x : Cell)
    (hp : 0 < labels.length) (bad : ¬ clear K labels x) :
    1/100 ≤ total labels (fun w => truncated K (100*K*labels.length) w x) := by
  let P := labels.length
  let R := 100*K*P
  have cut : 100*K ≤ R := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul_left _ hp)
  have nn (w) : 0 ≤ truncated K R w x := by
    have h := (charge_identity K w x).1
    unfold truncated
    split <;> grind
  apply Classical.byContradiction
  intro small
  apply bad
  constructor
  · intro w hw
    apply Nat.lt_of_not_ge
    intro h
    exact small (Rat.le_trans (charge_near K R w x h cut)
      (total_at_least labels _ nn w hw))
  have bound (w) : 2 * (P : Rat) * (charge K w x - truncated K R w x) ≤ 1 := by
    have h := tail K P w x
    by_cases near : distance w x ≤ R
    · unfold truncated
      rw [ite_eq_left near]
      grind
    have old : ¬ distance w x ≤ 2*K*P := by
      have bigger : 2*K*P ≤ R := Nat.mul_le_mul_right P (by omega)
      omega
    unfold truncated at h ⊢
    rw [ite_eq_right old] at h
    rw [ite_eq_right near]
    exact h
  have summed := total_mono labels _ (fun _ => 1) (by intro w _; exact bound w)
  rw [total_mul, total_sub, total_const] at summed
  have p : (0 : Rat) < P := by exact_mod_cast hp
  have hsmall : ¬ 1/100 ≤ total labels (fun w => truncated K R w x) := small
  have h : total labels (fun w => charge K w x) -
      total labels (fun w => truncated K R w x) ≤ 1/2 := by
    apply Rat.le_of_mul_le_mul_left _ p
    unfold P R at *
    grind
  grind

/-- The exceptional set has at most 90000 K² P² squares in the
unbounded lattice. K can be any integer at least the physical base
length, and restricting to an arbitrary finite board only lowers the count. -/
theorem exceptional_count (K : Nat) (labels starts : List Cell)
    (hp : 0 < labels.length) (nd : starts.Nodup)
    (bad : ∀ x ∈ starts, ¬ clear K labels x) :
    starts.length ≤ 90000 * K^2 * labels.length^2 := by
  let R := 100*K*labels.length
  have h := total_mono starts (fun _ => 1/100)
    (fun x => total labels (fun w => truncated K R w x))
    (by intro x hx; exact failure K labels x hp (bad x hx))
  rw [total_const, exchange] at h
  have g := total_mono labels (fun w => total starts (truncated K R w))
    (fun _ => 9 * (K : Rat) * R) (by intro w _; exact label_sum K R w starts nd)
  rw [total_const] at g
  have combined := Rat.le_trans h g
  unfold R at combined
  rw [Rat.natCast_mul, Rat.natCast_mul] at combined
  have result : (starts.length : Rat) ≤ 90000 * (K : Rat)^2 * (labels.length : Rat)^2 := by
    grind
  exact_mod_cast result

end GridCount
