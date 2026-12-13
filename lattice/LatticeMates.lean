import Std

/- Lattice knights on the full integer plane. A strategy consists of White
   moves with a branch for every legal square of the lone Black king. -/
namespace LatticeKnights

abbrev Square := Int × Int

def plus (p q : Square) : Square := (p.1 + q.1, p.2 + q.2)

def steps : List Square :=
  [(-1,-1),(0,-1),(1,-1),(-1,0),(1,0),(-1,1),(0,1),(1,1)]

def jumps : List Square :=
  [(-1,-2),(1,-2),(-2,-1),(2,-1),(-2,1),(2,1),(-1,2),(1,2)]

structure Position where
  knights : Square → Bool
  white : Option Square
  black : Square

def start (s : Int) (royal : Bool) : Position :=
  let king := if royal then some (s,0) else none
  ⟨fun p => p != (0,0) && some p != king && p.1 % s == 0 && p.2 % s == 0,king,(0,0)⟩

def close (p q : Square) : Bool :=
  (p.1-q.1).natAbs ≤ 1 && (p.2-q.2).natAbs ≤ 1

def attacked (p : Position) (x : Square) : Bool :=
  p.white.any (close x) || jumps.any (fun d => p.knights (plus x d))

def replies (p : Position) : List Square :=
  (steps.map (plus p.black)).filter (fun x => !attacked p x)

def respond (p : Position) (q : Square) : Position :=
  ⟨fun x => x != q && p.knights x,p.white,q⟩

def move (p : Position) (a b : Square) : Option Position := do
  if p.knights b || some b == p.white || b == p.black then failure
  if some a == p.white then
    unless close a b && !close b p.black do failure
    return ⟨p.knights,some b,p.black⟩
  unless p.knights a && jumps.any (fun d => plus a d == b) do failure
  return ⟨fun x => x == b || (x != a && p.knights x),p.white,p.black⟩

/-- Number of remaining White moves, including the move giving mate. -/
def wins : Nat → Position → Prop
  | 0, _ => False
  | n+1, p => ∃ a b q, move p a b = some q ∧
      (attacked q q.black = true ∨ replies q ≠ []) ∧
      ∀ t ∈ replies q, wins n (respond q t)

inductive Plan where
  | go (a b : Square) (continuations : List (Square × Plan))

def check : Nat → Position → Plan → Bool
  | 0, _, _ => false
  | n+1, p, .go a b lines =>
    match move p a b with
    | none => false
    | some q =>
      (attacked q q.black || !(replies q).isEmpty) &&
        (replies q).all fun t => lines.any fun e => e.1 == t && check n (respond q t) e.2

theorem sound {n : Nat} {p : Position} {r : Plan} (h : check n p r = true) : wins n p := by
  induction n generalizing p r with
  | zero => simp [check] at h
  | succ n ih =>
    cases r with
    | go a b lines =>
      simp only [check] at h
      split at h
      · contradiction
      rename_i q played
      simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
        List.any_eq_true,beq_iff_eq] at h
      refine ⟨a,b,q,played,?_,?_⟩
      · rcases h.1 with live|live
        · exact .inl live
        exact .inr (by intro empty; simp [empty] at live)
      intro t legal
      obtain ⟨e,_,_,next⟩ := h.2 t legal
      exact ih next

def covers (p : Position) (n : Nat) (trees : List (Square × Plan)) : Bool :=
  (replies p).all fun q => trees.any fun e => e.1 == q && check n (respond p q) e.2

theorem covers_sound {p n trees} (h : covers p n trees = true) :
    ∀ q ∈ replies p, wins n (respond p q) := by
  simp only [covers,List.all_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  intro t legal
  obtain ⟨e,_,_,ok⟩ := h t legal
  exact sound ok

def playable (p : Position) : Bool :=
  !p.knights p.black && !attacked p p.black && !(replies p).isEmpty

theorem nonvacuous : ([2,3] : List Int).all (fun s =>
    [false,true].all fun royal => playable (start s royal)) = true := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def s2KnightsWhitePlan : Plan :=
  .go (-2,-4) (0,-3)
    [((-1,1), .go (-2,-2) (-1,0)
      [((-2,0), .go (2,-2) (0,-1) []),
       ((0,0), .go (-4,-2) (-2,-1) [])]),
     ((1,1), .go (0,-2) (1,0)
      [((0,0), .go (4,-2) (2,-1) []),
       ((2,0), .go (-2,-2) (0,-1) [])])]

theorem s2KnightsWhite : wins 3 (start 2 false) :=
  sound (r := s2KnightsWhitePlan) (by decide +kernel)
#print axioms s2KnightsWhite

private def s2KnightsBlackPlan : List (Square × Plan) :=
  [((-1,-1), .go (-2,-6) (-1,-4)
    [((-2,0), .go (-4,-2) (-2,-1)
      [((-3,-1), .go (-2,-4) (-1,-2) []),
       ((-1,-1), .go (-4,-4) (-3,-2) [])]),
     ((0,0), .go (-2,-2) (0,-1)
      [((-1,-1), .go (0,-4) (1,-2) []),
       ((1,-1), .go (-2,-4) (-1,-2) [])])]),
   ((1,-1), .go (0,-6) (1,-4)
    [((0,0), .go (-2,-2) (0,-1)
      [((-1,-1), .go (0,-4) (1,-2) []),
       ((1,-1), .go (-2,-4) (-1,-2) [])]),
     ((2,0), .go (0,-2) (2,-1)
      [((1,-1), .go (2,-4) (3,-2) []),
       ((3,-1), .go (0,-4) (1,-2) [])])]),
   ((-1,1), .go (0,-4) (-1,-2)
    [((-2,2), .go (-4,0) (-2,1)
      [((-3,1), .go (-2,-2) (-1,0) []),
       ((-1,1), .go (-4,-2) (-3,0) [])]),
     ((0,2), .go (-2,0) (0,1)
      [((-1,1), .go (0,-2) (1,0) []),
       ((1,1), .go (-2,-2) (-1,0) [])])]),
   ((1,1), .go (2,-4) (1,-2)
    [((0,2), .go (-2,0) (0,1)
      [((-1,1), .go (0,-2) (1,0) []),
       ((1,1), .go (-2,-2) (-1,0) [])]),
     ((2,2), .go (4,0) (2,1)
      [((1,1), .go (2,-2) (3,0) []),
       ((3,1), .go (0,-2) (1,0) [])])])]

theorem s2KnightsBlack : ∀ q ∈ replies (start 2 false),
    wins 3 (respond (start 2 false) q) :=
  covers_sound (trees := s2KnightsBlackPlan) (by decide +kernel)
#print axioms s2KnightsBlack

private def s2KingWhitePlan : Plan :=
  .go (0,-4) (1,-2)
    [((-1,1), .go (-2,-2) (-1,0)
      [((-2,0), .go (2,-2) (0,-1) [])])]

theorem s2KingWhite : wins 3 (start 2 true) :=
  sound (r := s2KingWhitePlan) (by decide +kernel)
#print axioms s2KingWhite

private def s2KingBlackPlan : List (Square × Plan) :=
  [((-1,-1), .go (-2,-2) (0,-1)
    [((0,-2), .go (-4,-4) (-2,-3) []),
     ((0,0), .go (0,-4) (1,-2) [])]),
   ((-1,1), .go (-2,0) (0,1)
    [((0,0), .go (-4,-2) (-2,-1) []),
     ((0,2), .go (0,-2) (1,0) [])])]

theorem s2KingBlack : ∀ q ∈ replies (start 2 true),
    wins 2 (respond (start 2 true) q) :=
  covers_sound (trees := s2KingBlackPlan) (by decide +kernel)
#print axioms s2KingBlack

private def s3KnightsWhitePlan : Plan :=
  .go (0,-3) (-1,-1)
    [((0,-1), .go (3,-3) (2,-1)
      [((-1,0), .go (-6,0) (-4,-1)
        [((0,-1), .go (-4,-1) (-2,-2) [])])]),
     ((-1,0), .go (-3,3) (-1,2)
      [((0,-1), .go (0,-6) (-1,-4)
        [((-1,0), .go (-1,-4) (-2,-2) [])])])]

theorem s3KnightsWhite : wins 4 (start 3 false) :=
  sound (r := s3KnightsWhitePlan) (by decide +kernel)
#print axioms s3KnightsWhite

private def s3KnightsBlackPlan : List (Square × Plan) :=
  [((0,-1), .go (0,-6) (-1,-4)
    [((-1,0), .go (0,-3) (-1,-1)
      [((0,-1), .go (0,3) (1,1)
        [((0,0), .go (-3,-3) (-1,-2) [])]),
       ((-2,0), .go (-3,3) (-1,2)
        [((-3,-1), .go (-6,0) (-5,-2) []),
         ((-1,0), .go (-1,-4) (-2,-2) [])]),
       ((0,0), .go (-3,3) (-1,2)
        [((0,-1), .go (0,3) (1,1) []),
         ((-1,0), .go (-1,-4) (-2,-2) [])])]),
     ((0,0), .go (0,-3) (-1,-1)
      [((0,-1), .go (0,3) (1,1)
        [((0,0), .go (-3,-3) (-1,-2) [])]),
       ((-1,0), .go (-3,3) (-1,2)
        [((0,-1), .go (0,3) (1,1) [])])]),
     ((1,0), .go (0,-3) (1,-1)
      [((0,-1), .go (0,3) (-1,1)
        [((0,0), .go (-3,-3) (-1,-2) [])]),
       ((0,0), .go (3,3) (1,2)
        [((0,-1), .go (0,3) (-1,1) []),
         ((1,0), .go (-3,0) (-1,1) [])]),
       ((2,0), .go (3,3) (1,2)
        [((3,-1), .go (6,0) (5,-2) []),
         ((1,0), .go (-3,0) (-1,1) [])])])]),
   ((-1,0), .go (-6,0) (-4,-1)
    [((0,-1), .go (-3,0) (-1,-1)
      [((0,-2), .go (3,-3) (2,-1)
        [((-1,-3), .go (0,-6) (-2,-5) []),
         ((0,-1), .go (-4,-1) (-2,-2) [])]),
       ((-1,0), .go (3,0) (1,1)
        [((0,0), .go (-3,-3) (-1,-2) [])]),
       ((0,0), .go (3,-3) (2,-1)
        [((0,-1), .go (-4,-1) (-2,-2) []),
         ((-1,0), .go (3,0) (1,1) [])])]),
     ((0,0), .go (0,-3) (-1,-1)
      [((0,-1), .go (3,-3) (2,-1)
        [((-1,0), .go (3,0) (1,1) [])]),
       ((-1,0), .go (3,0) (1,1)
        [((0,0), .go (-3,-3) (-1,-2) [])])]),
     ((0,1), .go (-3,0) (-1,1)
      [((-1,0), .go (3,0) (1,-1)
        [((0,0), .go (-3,-3) (-1,-2) [])]),
       ((0,0), .go (3,3) (2,1)
        [((-1,0), .go (3,0) (1,-1) []),
         ((0,1), .go (0,-3) (1,-1) [])]),
       ((0,2), .go (3,3) (2,1)
        [((0,1), .go (0,-3) (1,-1) []),
         ((-1,3), .go (0,6) (-2,5) [])])])]),
   ((1,0), .go (0,-3) (1,-1)
    [((0,-1), .go (-3,-3) (-2,-1)
      [((1,0), .go (6,0) (4,-1)
        [((0,-1), .go (4,-1) (2,-2) [])])]),
     ((0,0), .go (-3,-3) (-2,-1)
      [((0,-1), .go (0,3) (-1,1) []),
       ((1,0), .go (6,0) (4,-1)
        [((0,-1), .go (4,-1) (2,-2) [])])]),
     ((2,0), .go (6,0) (4,-1)
      [((3,-1), .go (3,3) (2,1) []),
       ((1,0), .go (-3,0) (-1,1)
        [((0,0), .go (3,-3) (1,-2) [])])])]),
   ((0,1), .go (-3,0) (-1,1)
    [((-1,0), .go (-3,-3) (-1,-2)
      [((0,1), .go (0,6) (1,4)
        [((-1,0), .go (3,0) (1,-1) [])])]),
     ((0,0), .go (-3,-3) (-1,-2)
      [((-1,0), .go (3,0) (1,-1) []),
       ((0,1), .go (0,6) (1,4)
        [((-1,0), .go (3,0) (1,-1) [])])]),
     ((0,2), .go (0,6) (-1,4)
      [((0,1), .go (0,-3) (1,-1)
        [((0,0), .go (3,-3) (1,-2) [])]),
       ((-1,3), .go (3,3) (1,2) [])])])]

theorem s3KnightsBlack : ∀ q ∈ replies (start 3 false),
    wins 4 (respond (start 3 false) q) :=
  covers_sound (trees := s3KnightsBlackPlan) (by decide +kernel)
#print axioms s3KnightsBlack

private def s3KingWhitePlan : Plan :=
  .go (-3,0) (-1,-1)
    [((0,-1), .go (3,-3) (2,-1)
      [((-1,0), .go (-3,3) (-1,2)
        [((0,-1), .go (-1,2) (1,1) [])])]),
     ((-1,0), .go (-3,3) (-1,2)
      [((0,-1), .go (0,-6) (-1,-4)
        [((-1,0), .go (-1,-4) (-2,-2) [])])])]

theorem s3KingWhite : wins 4 (start 3 true) :=
  sound (r := s3KingWhitePlan) (by decide +kernel)
#print axioms s3KingWhite

private def s3KingBlackPlan : List (Square × Plan) :=
  [((0,-1), .go (-3,0) (-2,-2)
    [((0,-2), .go (0,-6) (-1,-4)
      [((-1,-3), .go (3,-3) (1,-2)
        [((-2,-3), .go (-3,-6) (-4,-4) [])])]),
     ((0,0), .go (-3,-3) (-1,-2)
      [((1,0), .go (0,-3) (-1,-1) []),
       ((0,1), .go (0,6) (-1,4)
        [((1,0), .go (0,-3) (-1,-1) [])])]),
     ((1,0), .go (-3,-3) (-1,-2)
      [((0,1), .go (0,6) (-1,4)
        [((1,0), .go (0,-3) (-1,-1) [])])])]),
   ((-1,0), .go (0,-3) (-2,-2)
    [((-2,0), .go (-6,0) (-4,-1)
      [((-3,-1), .go (-3,3) (-2,1)
        [((-3,-2), .go (-3,-6) (-4,-4) [])])]),
     ((0,0), .go (-3,-3) (-1,-2)
      [((1,0), .go (-3,0) (-1,-1) []),
       ((0,1), .go (0,6) (-1,4)
        [((1,0), .go (-3,0) (-1,-1) [])])]),
     ((0,1), .go (3,3) (2,1)
      [((1,0), .go (-3,0) (-1,-1) []),
       ((1,2), .go (3,6) (2,4)
        [((0,1), .go (-3,0) (-1,-1) []),
         ((2,3), .go (6,3) (4,2) [])])])]),
   ((1,0), .go (-3,0) (-1,-1)
    [((0,-1), .go (3,-3) (2,-1)
      [((-1,0), .go (-3,3) (-1,2)
        [((0,-1), .go (-1,2) (1,1) [])])]),
     ((0,0), .go (3,-3) (2,-1)
      [((0,-1), .go (0,3) (1,1) []),
       ((-1,0), .go (-3,3) (-1,2)
        [((0,-1), .go (-1,2) (1,1) [])])])]),
   ((0,1), .go (-3,0) (-2,2)
    [((0,0), .go (3,-3) (2,-1)
      [((0,-1), .go (3,-6) (2,-4)
        [((1,0), .go (0,3) (-1,1) [])]),
       ((1,0), .go (0,3) (-1,1) [])]),
     ((1,0), .go (-3,3) (-1,2)
      [((0,-1), .go (0,-6) (-1,-4)
        [((1,0), .go (0,3) (-1,1) [])])]),
     ((0,2), .go (0,6) (-1,4)
      [((-1,3), .go (3,3) (1,2)
        [((-2,3), .go (0,3) (-1,1) [])])])])]

theorem s3KingBlack : ∀ q ∈ replies (start 3 true),
    wins 4 (respond (start 3 true) q) :=
  covers_sound (trees := s3KingBlackPlan) (by decide +kernel)
#print axioms s3KingBlack

end LatticeKnights
