import Reach250.GadgetDiameter
import Reach250.Locality

/-! Public column and depth labels for batched CONGEST simulation.
The two input-dependent graph parts affect only their own end column. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r H : Nat}

def dep : Vertex N L r → Nat
  | .inl _ => 0
  | .inr (.inl (_,d)) => d.val
  | .inr (.inr _) => L

def col : Vertex N L r → Nat
  | .inl x => x.2.2.val
  | .inr (.inl (i,_)) => i.val*L
  | .inr (.inr _) => 0

theorem col_le (x : Vertex N L r) : col x ≤ L*r := by
  rcases x with x|⟨⟨i,d⟩|x⟩
  · exact Nat.le_of_lt_succ x.2.2.isLt
  · change i.val*L ≤ L*r
    rw [Nat.mul_comm L r]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
  · simp [col]

theorem TrackForward.column {ell : Fin N → Fin N} {x y : Track N H}
    (h : TrackForward ell x y) :
    x.2.2.val ≤ y.2.2.val+1 ∧ y.2.2.val ≤ x.2.2.val+1 := by
  cases h <;> simp [entry,exit] <;> omega

theorem forward_depth {ell : Fin N → Fin N} {x y : Vertex N L r}
    (he : Forward ell x y) : dep x ≤ dep y+1 ∧ dep y ≤ dep x+1 := by
  cases he <;> simp [dep,onTrack,spoke,centre,branch,leaf] at * <;> omega

theorem forward_col {ell : Fin N → Fin N} {x y : Vertex N L r}
    (he : Forward ell x y) (hx : dep x < L) (hy : dep y < L) :
    col x ≤ col y+1 ∧ col y ≤ col x+1 := by
  cases he with
  | track he => exact he.column
  | relay x i d hd hcol => simp [col,onTrack,spoke,hcol]
  | spokeStep i d e h => simp [col,spoke]
  | spokeEnd i d h => simp [dep,centre] at hy
  | branchStart b d h => simp [dep,centre] at hx
  | branchStep b d e h => simp [dep,branch] at hx
  | leafEdge i => simp [dep,centre] at hx

theorem adj_depth {ell : Fin N → Fin N} {x y : Vertex N L r} (he : Adj ell x y) :
    dep x ≤ dep y+1 ∧ dep y ≤ dep x+1 := by
  rcases he with h|h
  · exact forward_depth h
  · exact (forward_depth h).symm

theorem adj_col {ell : Fin N → Fin N} {x y : Vertex N L r} (he : Adj ell x y)
    (hx : dep x < L) (hy : dep y < L) : col x ≤ col y+1 ∧ col y ≤ col x+1 := by
  rcases he with h|h
  · exact forward_col h hx hy
  · exact (forward_col h hy hx).symm

def hub (hL : 0 < L) (i : Fin (r+1)) : Vertex N L r := spoke i ⟨0,hL⟩
def firstSpoke (hL : 1 < L) (i : Fin (r+1)) : Vertex N L r := spoke i ⟨1,hL⟩

theorem positive_boundary (hL : 1 < L) {ell : Fin N → Fin N} {x y : Vertex N L r}
    (hx : dep x = 0) (hy : 0 < dep y) (he : Adj ell x y) :
    ∃ i, x = hub (by omega) i ∧ y = firstSpoke hL i := by
  rcases he with he|he
  · cases he with
    | track h => simp [dep,onTrack] at hy
    | relay x i d hd hcol => simp [dep,spoke,hd] at hy
    | spokeStep i d e h =>
      simp only [dep,spoke] at hx hy
      refine ⟨i,?_,?_⟩
      · unfold hub; congr 1; exact Fin.ext hx
      · unfold firstSpoke; congr 1; exact Fin.ext (by change e.val = 1; omega)
    | spokeEnd i d h =>
      simp only [dep,spoke] at hx
      omega
    | branchStart b d h => simp [dep,centre] at hx; omega
    | branchStep b d e h => simp [dep,branch] at hx; omega
    | leafEdge i => simp [dep,centre] at hx; omega
  · cases he <;> simp [dep,onTrack,spoke,centre,branch,leaf] at hx hy <;> omega

/-- A change in Bob's raw graph changes only layer edges at column H. -/
theorem lightTrack_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Track N H) (hcol : x.2.2.val ≠ H ∨ y.2.2.val ≠ H) :
    LightTrack ell A B x y ↔ LightTrack ell A B' x y := by
  constructor <;> intro he
  all_goals
    obtain ⟨hf,he⟩ := he
    refine ⟨hf,?_⟩
    cases hf with
    | rowFalse v j => exact Or.inl rfl
    | rowTrue v j => exact Or.inl rfl
    | vertical v side => exact Or.inl rfl
    | advance u v side hs =>
      cases side
      · exact he
      · simp [entry,exit,endCol] at hcol

/-- A change in Alice's raw graph changes only layer edges at column 0. -/
theorem lightTrack_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Track N H) (hcol : x.2.2.val ≠ 0 ∨ y.2.2.val ≠ 0) :
    LightTrack ell A B x y ↔ LightTrack ell A' B x y := by
  constructor <;> intro he
  all_goals
    obtain ⟨hf,he⟩ := he
    refine ⟨hf,?_⟩
    cases hf with
    | rowFalse v j => exact Or.inl rfl
    | rowTrue v j => exact Or.inl rfl
    | vertical v side => exact Or.inl rfl
    | advance u v side hs =>
      cases side
      · simp [entry,exit,endCol] at hcol
      · exact he

theorem light_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Vertex N L r) (hcol : col x ≠ L*r ∨ col y ≠ L*r) :
    Light ell A B x y ↔ Light ell A B' x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact lightTrack_left_congr ell A B B' x y hcol
  all_goals rfl

theorem light_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Vertex N L r) (hcol : col x ≠ 0 ∨ col y ≠ 0) :
    Light ell A B x y ↔ Light ell A' B x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact lightTrack_right_congr ell A A' B x y hcol
  all_goals rfl

theorem weight_left_congr (ell : Fin N → Fin N) (A B B' : Graph N)
    (x y : Vertex N L r) (hx : col x ≠ L*r) :
    weight ell A B x y = weight ell A B' x y := by
  classical
  simp only [weight,light_left_congr ell A B B' x y (Or.inl hx),
    light_left_congr ell A B B' y x (Or.inr hx)]

theorem weight_right_congr (ell : Fin N → Fin N) (A A' B : Graph N)
    (x y : Vertex N L r) (hx : col x ≠ 0) :
    weight ell A B x y = weight ell A' B x y := by
  classical
  simp only [weight,light_right_congr ell A A' B x y (Or.inl hx),
    light_right_congr ell A A' B y x (Or.inr hx)]

theorem central_weight_congr (ell : Fin N → Fin N) (A A' B B' : Graph N)
    (x y : Vertex N L r) (hx : 0 < dep x) :
    weight ell A B x y = weight ell A' B' x y := by
  classical
  rcases x with x|x
  · simp [dep] at hx
  · rcases y with y|y <;> simp [weight,Light]

end
end Reach250.Gadget
