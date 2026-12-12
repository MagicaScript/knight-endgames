import Std

/-!
Fold the integer grid with a half-unit pitch into [0,L]². A square
in the moving window has a short injective code whenever its image
is within the support of one label's kernel.
-/

namespace Fold

/-- Twice the reflected coordinate, avoiding division in the folding map. -/
def wave (L z : Int) : Int :=
  min (z % (4*L)) (4*L - z % (4*L))

private theorem reduced (L z : Int) (hL : 0 < L) :
    0 ≤ z % (4*L) ∧ z % (4*L) < 4*L := by
  have low := Int.emod_nonneg z (show 4*L ≠ 0 by omega)
  have high := Int.emod_lt z (show 4*L ≠ 0 by omega)
  omega

theorem range (L z : Int) (hL : 0 < L) :
    0 ≤ wave L z ∧ wave L z ≤ 2*L := by
  have h := reduced L z hL
  unfold wave
  omega

private theorem forward (L z : Int) (hL : 0 < L) :
    -1 ≤ wave L (z+1) - wave L z ∧ wave L (z+1) - wave L z ≤ 1 := by
  have h := reduced L z hL
  have he : (z+1) % (4*L) = (z % (4*L) + 1) % (4*L) :=
    (Int.emod_add_emod z (4*L) 1).symm
  unfold wave
  rw [he]
  by_cases wrap : z % (4*L) + 1 = 4*L
  · rw [wrap, Int.emod_self]
    omega
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ z % (4*L) + 1) (by omega : z % (4*L) + 1 < 4*L)]
  omega

theorem step (L x y : Int) (hL : 0 < L) (lo : x-y ≥ -1) (hi : x-y ≤ 1) :
    -1 ≤ wave L x - wave L y ∧ wave L x - wave L y ≤ 1 := by
  rcases (show x = y ∨ x = y+1 ∨ y = x+1 by omega) with same | first | second
  · rw [same]
    omega
  · rw [first]
    exact forward L y hL
  rw [second]
  have h := forward L x hL
  omega

def visible (L c z : Int) : Prop := -2*L < z-c ∧ z-c < 2*L

def supported (L z : Int) (v : Rat) : Prop :=
  -18 < (wave L z : Rat)/2 - v ∧ (wave L z : Rat)/2 - v < 18

private def index (L z : Int) (v : Rat) : Int := wave L z - (2*v).floor + 36

private theorem index_bounds (L z : Int) (v : Rat) (h : supported L z v) :
    0 ≤ index L z v ∧ index L z v ≤ 72 := by
  have low := Rat.floor_le (2*v)
  have high := Rat.lt_floor_add_one (2*v)
  unfold supported at h
  unfold index
  have lower : ((2*v).floor : Rat) ≤ (wave L z : Rat) + 36 := by grind
  have upper : (wave L z : Rat) < ((2*v).floor : Rat) + 37 := by
    rw [Rat.intCast_add] at high
    grind
  have a : (2*v).floor ≤ wave L z + 36 := by exact_mod_cast lower
  have b : wave L z < (2*v).floor + 37 := by exact_mod_cast upper
  omega

private def code (L z : Int) (v : Rat) : Nat :=
  2 * (index L z v).toNat + if z % (4*L) = wave L z then 0 else 1

private theorem code_bound (L z : Int) (v : Rat) (h : supported L z v) :
    code L z v < 150 := by
  have hi := index_bounds L z v h
  unfold code
  split <;> omega

private theorem unique_residue (L c x y : Int)
    (vx : visible L c x) (vy : visible L c y)
    (eq : x % (4*L) = y % (4*L)) : x = y := by
  unfold visible at vx vy
  have dvd := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  have h : x-y = 0 := by
    rcases (show x-y = 0 ∨ 0 < x-y ∨ 0 < -(x-y) by omega) with z | p | n
    · exact z
    · have := Int.le_of_dvd p dvd
      omega
    · have := Int.le_of_dvd n (Int.dvd_neg.mpr dvd)
      omega
  omega

private theorem injective (L c x y : Int) (v : Rat)
    (vx : visible L c x) (vy : visible L c y)
    (sx : supported L x v) (sy : supported L y v)
    (eq : code L x v = code L y v) : x = y := by
  apply unique_residue L c x y vx vy
  have ix := index_bounds L x v sx
  have iy := index_bounds L y v sy
  unfold code index wave at *
  split at eq <;> split at eq <;> omega

abbrev Cell := Int × Int

def contributes (L : Int) (c : Cell) (w : Rat × Rat) (z : Cell) : Prop :=
  visible L c.1 z.1 ∧ visible L c.2 z.2 ∧ supported L z.1 w.1 ∧ supported L z.2 w.2

private def cellCode (L : Int) (w : Rat × Rat) (z : Cell) :=
  code L z.1 w.1 + 150 * code L z.2 w.2

private theorem distinct (L : Int) (c : Cell) (w : Rat × Rat) (a b : Cell)
    (ha : contributes L c w a) (hb : contributes L c w b)
    (h : cellCode L w a = cellCode L w b) : a = b := by
  have ax := code_bound L a.1 w.1 ha.2.2.1
  have bx := code_bound L b.1 w.1 hb.2.2.1
  unfold cellCode at h
  exact Prod.ext
    (injective L c.1 a.1 b.1 w.1 ha.1 hb.1 ha.2.2.1 hb.2.2.1 (by omega))
    (injective L c.2 a.2 b.2 w.2 ha.2.1 hb.2.1 ha.2.2.2 hb.2.2.2 (by omega))

theorem support_bound (L : Int) (c : Cell) (w : Rat × Rat) (cells : List Cell)
    (unique : cells.Nodup) (h : ∀ z ∈ cells, contributes L c w z) :
    cells.length ≤ 22500 := by
  have nd : (cells.map (cellCode L w)).Nodup := by
    induction cells with
    | nil => simp
    | cons a rest ih =>
      simp only [List.nodup_cons] at unique
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih unique.2 (by intro z hz; exact h z (by simp [hz]))⟩
      intro hit
      obtain ⟨b, hb, hb'⟩ := List.mem_map.mp hit
      have e := distinct L c w b a (h b (by simp [hb])) (h a (by simp)) hb'
      exact unique.1 (e ▸ hb)
  have sub : (cells.map (cellCode L w)) ⊆ List.range 22500 := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
    have hx := code_bound L z.1 w.1 (h z hz).2.2.1
    have hy := code_bound L z.2 w.2 (h z hz).2.2.2
    unfold cellCode
    rw [List.mem_range]
    omega
  simpa using nd.length_le_of_subset sub

end Fold
