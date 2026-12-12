import Std

/-!
A certificate for advancing two rows of knights on the square board or
inside a strip with an independently guarded side. Zero-based coordinates.
-/

namespace Wall

def apart (d x y : Nat) : Prop := x + d = y ∨ y + d = x

def blocks (w : Nat) := (w + 3) / 4
def left (w i : Nat) := min (4*i + 1) (w-2)
def files (w : Nat) :=
  (List.range (blocks w)).flatMap fun i => [left w i, left w i + 1]

theorem cost (w : Nat) : (files w).length = 2 * blocks w := by
  simp [files, List.length_flatMap, List.map_const']
  omega

theorem member (w c : Nat) :
    c ∈ files w ↔ ∃ i, i < blocks w ∧ (c = left w i ∨ c = left w i + 1) := by
  simp [files]

theorem inside {w c : Nat} (hw : 4 ≤ w) (hc : c ∈ files w) : c < w := by
  obtain ⟨i, _, hi⟩ := (member w c).mp hc
  unfold left at hi
  omega

theorem separate {w i j : Nat} (hij : i < j) (hj : j < blocks w) :
    left w i + 1 < left w j := by
  unfold blocks at hj
  unfold left
  omega

theorem disjoint (w : Nat) : (files w).Nodup := by
  unfold files
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    simp
  · have h : (List.range (blocks w)).Pairwise (· < ·) := List.pairwise_lt_range
    refine List.Pairwise.imp_of_mem ?_ h
    intro i j _ hj hlt
    have dis := separate hlt (List.mem_range.mp hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intros
    omega

theorem cover {w x : Nat} (hw : 4 ≤ w) (hx : x < w) :
    ∃ c ∈ files w, apart 1 x c := by
  let i := x / 4
  have hi : i < blocks w := by unfold blocks i; omega
  have a := (member w (left w i)).mpr ⟨i, hi, Or.inl rfl⟩
  have b := (member w (left w i+1)).mpr ⟨i, hi, Or.inr rfl⟩
  have h : apart 1 x (left w i) ∨ apart 1 x (left w i+1) := by
    unfold apart left i
    omega
  exact h.elim (fun z => ⟨_, a, z⟩) (fun z => ⟨_, b, z⟩)

theorem gaps {w x : Nat} (hw : 4 ≤ w) (hx : x < w) (hx' : x ∉ files w) :
    ∃ c ∈ files w, apart 2 x c := by
  let i := x / 4
  have hi : i < blocks w := by unfold blocks i; omega
  have a := (member w (left w i)).mpr ⟨i, hi, Or.inl rfl⟩
  have b := (member w (left w i+1)).mpr ⟨i, hi, Or.inr rfl⟩
  have ha : x ≠ left w i := fun h => hx' (h ▸ a)
  have hb : x ≠ left w i+1 := fun h => hx' (h ▸ b)
  have h : apart 2 x (left w i) ∨ apart 2 x (left w i+1) := by
    unfold apart left i at *
    omega
  exact h.elim (fun z => ⟨_, a, z⟩) (fun z => ⟨_, b, z⟩)

/-- Match a destination to the other file in its adjacent pair. -/
def swap (w x : Nat) :=
  if (List.range (blocks w)).any (fun i => left w i == x) then x+1 else x-1

theorem swap_pair {w i : Nat} (hi : i < blocks w) :
    swap w (left w i) = left w i+1 ∧ swap w (left w i+1) = left w i := by
  have hn : ¬∃ j, j < blocks w ∧ left w j = left w i + 1 := by
    rintro ⟨j, hj, eq⟩
    by_cases h : i < j
    · have := separate h hj
      omega
    · by_cases h' : j < i
      · have := separate h' hi
        omega
      · have eq' : i = j := by omega
        subst j
        omega
  simp only [swap, List.any_eq_true, List.mem_range, beq_iff_eq]
  rw [ite_eq_left (show ∃ j, j < blocks w ∧ left w j = left w i from ⟨i, hi, rfl⟩), ite_eq_right hn]
  omega

theorem delivery {w d : Nat} (hd : d ∈ files w) :
    swap w d ∈ files w ∧ swap w (swap w d) = d ∧ apart 1 d (swap w d) := by
  obtain ⟨i, hi, h⟩ := (member _ _).mp hd
  obtain ⟨a, b⟩ := swap_pair hi
  rcases h with rfl|rfl
  · rw [a, b]
    exact ⟨(member _ _).mpr ⟨i, hi, Or.inr rfl⟩, rfl, Or.inl rfl⟩
  · rw [b, a]
    exact ⟨(member _ _).mpr ⟨i, hi, Or.inl rfl⟩, rfl, Or.inr rfl⟩

structure Square where
  x : Nat
  y : Nat

def Board (w h : Nat) (k : Square) := k.x < w ∧ k.y < h

def nextTo (a b : Square) : Prop :=
  a.x ≤ b.x + 1 ∧ b.x ≤ a.x + 1 ∧ a.y ≤ b.y + 1 ∧ b.y ≤ a.y + 1 ∧
  (a.x ≠ b.x ∨ a.y ≠ b.y)

def jump (a b : Square) : Prop :=
  (apart 1 a.x b.x ∧ apart 2 a.y b.y) ∨ (apart 2 a.x b.x ∧ apart 1 a.y b.y)

/-- The fixed row is f. Each knight in transit is identified by its destination file. -/
def knights (w f : Nat) (todo : List Nat) (a : Square) : Prop :=
  (a.x ∈ files w ∧ a.y = f) ∨
  ∃ c ∈ files w, (c ∈ todo ∧ a.x = swap w c ∧ a.y + 1 = f) ∨
    (c ∉ todo ∧ a.x = c ∧ a.y = f + 1)

def check (w f : Nat) (todo : List Nat) (k : Square) : Prop :=
  ∃ a, knights w f todo a ∧ jump a k

def reply (w h f : Nat) (todo : List Nat) (a b : Square) : Prop :=
  Board w h b ∧ nextTo a b ∧ ¬check w f todo b

theorem high {w f : Nat} {todo : List Nat} {a : Square}
    (ha : knights w f todo a) : a.y ≤ f + 1 := by
  rcases ha with ⟨_, h⟩ | ⟨_, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> omega

theorem far {w f : Nat} {todo : List Nat} {k : Square}
    (hy : f + 4 ≤ k.y) : ¬check w f todo k := by
  rintro ⟨a, ha, jump'⟩
  have := high ha
  unfold jump apart at jump'
  omega

theorem barrier {w h f : Nat} {todo : List Nat} {k q : Square}
    (hw : 4 ≤ w) (hy : f + 3 ≤ k.y) (ok : reply w h f todo k q) :
    f + 3 ≤ q.y ∧ ¬knights w f todo q := by
  obtain ⟨⟨hx, _⟩, ⟨_, _, near, _, _⟩, safe⟩ := ok
  obtain ⟨c, hc, dist⟩ := cover hw hx
  have h : q.y ≠ f + 2 := by
    intro eq
    exact safe ⟨⟨c, f⟩, Or.inl ⟨hc, rfl⟩, Or.inl ⟨Or.symm dist, Or.inl eq.symm⟩⟩
  exact ⟨by omega, fun taken => by have := high taken; omega⟩


theorem all_pending (w f : Nat) (a : Square) :
    knights w f (files w) a ↔ a.x ∈ files w ∧ (a.y = f ∨ a.y + 1 = f) := by
  constructor
  · rintro (⟨hm, hy⟩ | ⟨c, hc, ⟨_, hx, hy⟩ | ⟨he, _, _⟩⟩)
    · exact ⟨hm, .inl hy⟩
    · exact ⟨hx.symm ▸ (delivery hc).1, .inr hy⟩
    · contradiction
  · rintro ⟨hm, hy|hy⟩
    · exact .inl ⟨hm, hy⟩
    · have h := delivery hm
      exact .inr ⟨_, h.1, .inl ⟨h.1, h.2.1.symm, hy⟩⟩

theorem same_rows (w f : Nat) (a : Square) :
    knights w f [] a ↔ knights w (f+1) (files w) a := by
  rw [all_pending]
  simp only [knights, List.not_mem_nil, false_and, false_or, not_false_eq_true, true_and]
  constructor
  · rintro (⟨hm, hy⟩ | ⟨c, hc, hx, hy⟩)
    · exact ⟨hm, .inr (by omega)⟩
    · exact ⟨hx.symm ▸ hc, .inl hy⟩
  · rintro ⟨hm, hy|hy⟩
    · exact .inr ⟨a.x, hm, rfl, hy⟩
    · exact .inl ⟨hm, by omega⟩

def step (w h f : Nat) (todo : List Nat) (d : Nat) (k : Square) : Prop :=
  let src := Square.mk (swap w d) (f-1)
  let dst := Square.mk d (f+1)
  Board w h src ∧ Board w h dst ∧ jump src dst ∧ dst.y < k.y ∧
  knights w f todo src ∧ ¬knights w f todo dst ∧
  ∀ a, knights w f (todo.erase d) a ↔
    (a.x = dst.x ∧ a.y = dst.y) ∨
    (knights w f todo a ∧ (a.x ≠ src.x ∨ a.y ≠ src.y))

theorem legal_delivery {w h f d : Nat} {todo : List Nat} {k : Square} (hw : 4 ≤ w)
    (hk : Board w h k) (hy : f + 3 ≤ k.y) (hf : 2 ≤ f)
    (nodup : todo.Nodup) (mem : d ∈ files w) (hd : d ∈ todo) :
    step w h f todo d k := by
  obtain ⟨hc, inv, dist⟩ := delivery mem
  have height := hk.2
  have gone : d ∉ todo.erase d := List.Nodup.not_mem_erase nodup
  refine ⟨⟨inside hw hc, by dsimp; omega⟩, ⟨inside hw mem, by dsimp; omega⟩,
    .inl ⟨Or.symm dist, .inl (by dsimp; omega)⟩, by dsimp; omega,
    .inr ⟨_, mem, .inl ⟨hd, rfl, by dsimp; omega⟩⟩, ?_, ?_⟩
  · rintro (⟨_, eq⟩ | ⟨c, _, ⟨_, _, eq⟩ | ⟨hn, eq, _⟩⟩)
    · simp at eq
    · dsimp at eq; omega
    · exact hn (eq ▸ hd)
  · intro a
    have inj : ∀ c ∈ files w, swap w c = swap w d → c = d := by
      intro c h eq
      have z := congrArg (swap w) eq
      rwa [(delivery h).2.1, inv] at z
    have erased (c : Nat) : c ∈ todo.erase d ↔ c ≠ d ∧ c ∈ todo := by
      constructor
      · intro e
        exact ⟨fun eq => gone (eq ▸ e), List.mem_of_mem_erase e⟩
      · rintro ⟨hne, hh⟩
        exact (List.mem_erase_of_ne hne).mpr hh
    simp only [knights, erased]
    constructor
    · rintro (⟨hm, hy'⟩ | ⟨c, hm, ⟨⟨hne, hh⟩, hx, hy'⟩ | ⟨he, hx, hy'⟩⟩)
      · exact .inr ⟨.inl ⟨hm, hy'⟩, .inr (by omega)⟩
      · exact .inr ⟨.inr ⟨c, hm, .inl ⟨hh, hx, hy'⟩⟩, .inl (fun e => hne (inj c hm (hx.symm.trans e)))⟩
      · by_cases cd : c = d
        · exact .inl ⟨hx.trans cd, hy'⟩
        · exact .inr ⟨.inr ⟨c, hm, .inr ⟨fun v => he ⟨cd,v⟩, hx, hy'⟩⟩, .inr (by omega)⟩
    · rintro (⟨hx, hy'⟩ | ⟨⟨hm, hy'⟩ | ⟨c, hm, ⟨hh, hx, hy'⟩ | ⟨he, hx, hy'⟩⟩, hne⟩)
      · exact .inr ⟨d, mem, .inr ⟨fun v => v.1 rfl, hx, hy'⟩⟩
      · exact .inl ⟨hm, hy'⟩
      · have cd : c ≠ d := by
          intro e
          subst c
          omega
        exact .inr ⟨c, hm, .inl ⟨⟨cd, hh⟩, hx, hy'⟩⟩
      · exact .inr ⟨c, hm, .inr ⟨fun v => he v.2, hx, hy'⟩⟩

/-- A finite winning strategy. A delivery needs either check or a legal
reply, so leaving Black in stalemate cannot certify a win. -/
inductive Sweep (w h : Nat) : Nat → List Nat → Square → Prop where
  | advance {f k} (more : Sweep w h (f+1) (files w) k) : Sweep w h f [] k
  | deliver {f k todo} (d : Nat) (pending : d ∈ todo) (legal : step w h f todo d k)
      (live : check w f (todo.erase d) k ∨ ∃ q, reply w h f (todo.erase d) k q)
      (next : ∀ q, reply w h f (todo.erase d) k q → Sweep w h f (todo.erase d) q) :
      Sweep w h f todo k

theorem needed {w f : Nat} {todo : List Nat} {k : Square} (hw : 4 ≤ w)
    (hx : k.x < w) (hy : k.y = f + 3) (safe : ¬check w f todo k) :
    ∃ d ∈ todo, d ∈ files w ∧ apart 1 d k.x := by
  obtain ⟨c, hc, dist⟩ := cover hw hx
  have sep : apart 1 c k.x := Or.symm dist
  refine ⟨c, ?_, hc, sep⟩
  apply Classical.byContradiction; intro h
  exact safe ⟨⟨c, f+1⟩, Or.inr ⟨c, hc, Or.inr ⟨h, rfl, rfl⟩⟩,
    Or.inl ⟨sep, Or.inl hy.symm⟩⟩

theorem choose {w h f : Nat} {todo : List Nat} {k : Square} (hw : 4 ≤ w)
    (hk : Board w h k) (hy : f + 3 ≤ k.y) (safe : ¬check w f todo k)
    (nodup : todo.Nodup) (ne : todo ≠ []) :
    ∃ d ∈ todo, check w f (todo.erase d) k ∨ ∃ q, reply w h f (todo.erase d) k q := by
  obtain ⟨hx, hy'⟩ := hk
  by_cases edge : k.y = f + 3
  · obtain ⟨d, hd, hcol, sep⟩ := needed hw hx edge safe
    have gone : d ∉ todo.erase d := (List.Nodup.not_mem_erase nodup)
    exact ⟨d, hd, Or.inl ⟨⟨d, f+1⟩, Or.inr ⟨d, hcol, Or.inr ⟨gone, rfl, rfl⟩⟩,
      Or.inl ⟨sep, Or.inl edge.symm⟩⟩⟩
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
    let q : Square := ⟨if k.x = 0 then 1 else k.x - 1, k.y⟩
    refine ⟨d, hd, Or.inr ⟨q, ?_, ?_, far ?_⟩⟩
    · simp only [Board, q]; split <;> omega
    · simp only [nextTo, q]; split <;> omega
    · simp only [q]; omega

theorem win (w h f : Nat) (todo : List Nat) (k : Square) (hw : 4 ≤ w)
    (hk : Board w h k) (hy : f + 3 ≤ k.y) (safe : ¬check w f todo k)
    (nodup : todo.Nodup) (sub : todo ⊆ files w) (hf : 2 ≤ f) : Sweep w h f todo k := by
  by_cases empty : todo = []
  · subst todo
    have step : f + 4 ≤ k.y := by
      apply Classical.byContradiction; intro small
      obtain ⟨d, hd, _⟩ := needed hw hk.1 (show k.y = f + 3 by omega) safe
      simp at hd
    apply Sweep.advance
    refine win w h (f+1) (files w) k hw hk (by omega) ?_ (disjoint w) (by exact fun _ h => h) (by omega)
    rintro ⟨a, ha, attack⟩
    have hb : a.y ≤ f + 1 := by
      rcases ha with ⟨_, h₁⟩ | ⟨_, he, ⟨_, _, h₁⟩ | ⟨hn, _, _⟩⟩
      · omega
      · omega
      · contradiction
    unfold jump apart at attack
    omega
  · obtain ⟨d, hd, live⟩ := choose hw hk hy safe nodup empty
    apply Sweep.deliver d hd (legal_delivery hw hk hy hf nodup (sub hd) hd) live
    intro q ok
    exact win w h f (todo.erase d) q hw ok.1 (barrier hw hy ok).1 ok.2.2 (nodup.erase d) (fun _ h => sub (List.mem_of_mem_erase h)) hf
termination_by (h-f, todo.length)
decreasing_by
  · have := hk.2; decreasing_tactic
  · have hl := List.length_erase_of_mem hd
    have : 0 < todo.length := List.length_pos_iff.mpr empty
    decreasing_tactic

/-- White starts with rows 1 and 2, with the white king at (0,0).
White to move implies that the black king is neither occupied nor checked. -/
theorem clearance {w : Nat} {k : Square} (hw : 4 ≤ w) (hx : k.x < w)
    (free : ¬knights w 2 (files w) k) (safe : ¬check w 2 (files w) k) : 5 ≤ k.y := by
  rw [all_pending] at free
  have outer : k.y = 0 ∨ k.y = 3 ∨ k.y = 4 → False := by
    intro e
    obtain ⟨c, hc, dist⟩ := cover hw hx
    let r := if k.y = 3 then 1 else 2
    apply safe
    refine ⟨⟨c,r⟩, (all_pending _ _ _).mpr ⟨hc, ?_⟩, Or.inl ⟨Or.symm dist, ?_⟩⟩
    · dsimp [r]; split <;> omega
    · dsimp [apart,r]; split <;> omega
  have inner : k.y = 1 ∨ k.y = 2 → False := by
    intro e
    have notin : k.x ∉ files w := fun h => free ⟨h, by omega⟩
    obtain ⟨c, hc, dist⟩ := gaps hw hx notin
    let r := 3 - k.y
    apply safe
    exact ⟨⟨c,r⟩, (all_pending _ _ _).mpr ⟨hc, by dsimp [r]; omega⟩,
      Or.inr ⟨Or.symm dist, by dsimp [apart,r]; omega⟩⟩
  by_cases h : 5 ≤ k.y
  · exact h
  · by_cases small : k.y = 1 ∨ k.y = 2
    · exact False.elim (inner small)
    · exact False.elim (outer (by omega))

theorem all_starts {n : Nat} (hn : 6 ≤ n) (k : Square) (hk : Board n n k)
    (free : ¬knights n 2 (files n) k) (safe : ¬check n 2 (files n) k) :
    Sweep n n 2 (files n) k :=
  win _ _ _ _ _ (by omega) hk (clearance (by omega) hk.1 free safe) safe
    (disjoint _) (fun _ h => h) (by decide)

theorem count (n : Nat) :
    2 * (files n).length = 4 * ((n+3)/4) ∧ 2 * (files n).length ≤ n + 3 := by
  rw [cost]
  unfold blocks
  omega

#print axioms all_starts
#print axioms same_rows
#print axioms barrier
#print axioms disjoint
#print axioms count

end Wall
