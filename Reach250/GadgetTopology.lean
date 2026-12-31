import Reach250.GadgetVertex

/-! The public topology and all oriented light steps. A layer edge is
present in the topology regardless of its input-dependent weight. -/
namespace Reach250.Gadget
open AtlasA

variable {N L r H : Nat}

inductive TrackForward (ell : Fin N → Fin N) : Track N H → Track N H → Prop
  | rowFalse (v : Fin N) (j : Fin H) :
      TrackForward ell (v,false,j.castSucc) (v,false,j.succ)
  | rowTrue (v : Fin N) (j : Fin H) :
      TrackForward ell (v,true,j.succ) (v,true,j.castSucc)
  | vertical (v : Fin N) (side : Bool) :
      TrackForward ell (entry v side) (exit v side)
  | advance (u v : Fin N) (side : Bool) (h : (ell v).val = (ell u).val+1) :
      TrackForward ell (exit u side) (entry v side)

theorem TrackForward.delta {ell : Fin N → Fin N} {x y : Track N H}
    (h : TrackForward ell x y) : phi ell y = phi ell x+1 ∨ phi ell y = phi ell x+H := by
  cases h with
  | rowFalse v j => exact Or.inl (phi_step_false ell v j)
  | rowTrue v j => exact Or.inl (phi_step_true ell v j)
  | vertical v side => exact Or.inr (phi_vertical ell v side)
  | advance u v side h => exact Or.inl (phi_layer ell u v side h)

theorem TrackForward.increase {ell : Fin N → Fin N} {x y : Track N H}
    (hH : 0 < H) (h : TrackForward ell x y) : phi ell x < phi ell y := by
  rcases h.delta with h|h <;> omega

/-- Only the endpoints of an advance depend on an input arc; all other
track steps preserve the original vertex and are light automatically. -/
def LightTrack (ell : Fin N → Fin N) (A B : Graph N) (x y : Track N H) : Prop :=
  TrackForward ell x y ∧
    (x.1 = y.1 ∨ (if y.2.1 then B x.1 y.1 else A x.1 y.1) = true)

theorem LightTrack.projects {ell : Fin N → Fin N} {A B : Graph N} {x y : Track N H}
    (h : LightTrack ell A B x y) : x.1 = y.1 ∨ A x.1 y.1 = true ∨ B x.1 y.1 = true := by
  rcases h.2 with h|h
  · exact Or.inl h
  · cases hb : y.2.1
    · exact Or.inr (Or.inl (by simpa [hb] using h))
    · exact Or.inr (Or.inr (by simpa [hb] using h))

inductive Forward (ell : Fin N → Fin N) : Vertex N L r → Vertex N L r → Prop
  | track {x y : Track N (L*r)} (h : TrackForward ell x y) :
      Forward ell (onTrack x) (onTrack y)
  | relay (x : Track N (L*r)) (i : Fin (r+1)) (d : Fin L)
      (hd : d.val = 0) (hx : x.2.2.val = i.val*L) :
      Forward ell (onTrack x) (spoke i d)
  | spokeStep (i : Fin (r+1)) (d e : Fin L) (h : e.val = d.val+1) :
      Forward ell (spoke i d) (spoke i e)
  | spokeEnd (i : Fin (r+1)) (d : Fin L) (h : d.val+1 = L) :
      Forward ell (spoke i d) centre
  | branchStart (b : Bool) (d : Fin (2*L)) (h : d.val = 0) :
      Forward ell centre (branch b d)
  | branchStep (b : Bool) (d e : Fin (2*L)) (h : e.val = d.val+1) :
      Forward ell (branch b d) (branch b e)
  | leafEdge (i : Fin (size L-coreSize N L r)) :
      Forward ell centre (leaf i)

def Adj (ell : Fin N → Fin N) (x y : Vertex N L r) : Prop :=
  Forward ell x y ∨ Forward ell y x

theorem forward_ne {ell : Fin N → Fin N} {x y : Vertex N L r}
    (hH : 0 < L*r) (h : Forward ell x y) : x ≠ y := by
  cases h with
  | track h =>
    intro he
    have he' := Sum.inl.inj he
    exact (ne_of_lt (h.increase hH)) (congrArg (phi ell) he')
  | relay => simp [onTrack,spoke]
  | spokeStep i d e h =>
    intro he
    have he' : d = e := by simpa [spoke] using he
    subst e
    omega
  | spokeEnd => simp [spoke,centre]
  | branchStart => simp [centre,branch]
  | branchStep b d e h =>
    intro he
    have he' : d = e := by simpa [branch] using he
    subst e
    omega
  | leafEdge => simp [centre,leaf]

theorem adj_symm (ell : Fin N → Fin N) (x y : Vertex N L r) :
    Adj ell x y ↔ Adj ell y x := or_comm

theorem adj_irrefl (ell : Fin N → Fin N) (hH : 0 < L*r) (x : Vertex N L r) :
    ¬ Adj ell x x := by
  rintro (h|h) <;> exact forward_ne hH h rfl

def Light (ell : Fin N → Fin N) (A B : Graph N) :
    Vertex N L r → Vertex N L r → Prop
  | .inl x,.inl y => LightTrack ell A B x y
  | _,_ => False

theorem light_forward {ell : Fin N → Fin N} {A B : Graph N} {x y : Vertex N L r}
    (h : Light ell A B x y) : Forward ell x y := by
  rcases x with x|x <;> rcases y with y|y
  · exact Forward.track h.1
  all_goals exact False.elim h

theorem light_increase {ell : Fin N → Fin N} {A B : Graph N} {x y : Vertex N L r}
    (hH : 0 < L*r) (h : Light ell A B x y) : heightPhi ell x < heightPhi ell y := by
  rcases x with x|x <;> rcases y with y|y
  · exact h.1.increase hH
  all_goals exact False.elim h

noncomputable def weight (ell : Fin N → Fin N) (A B : Graph N) (x y : Vertex N L r) : Nat := by
  classical
  exact if Light ell A B x y then heightPhi ell y-heightPhi ell x
    else if Light ell A B y x then heightPhi ell x-heightPhi ell y else size L

theorem weight_symm (ell : Fin N → Fin N) (A B : Graph N) (x y : Vertex N L r)
    (hH : 0 < L*r) : weight ell A B x y = weight ell A B y x := by
  classical
  by_cases h : Light ell A B x y
  · have hn : ¬ Light ell A B y x := fun hy =>
      (not_lt_of_ge (light_increase hH h).le) (light_increase hH hy)
    simp [weight,h,hn]
  · by_cases hy : Light ell A B y x <;> simp [weight,h,hy]

theorem weight_le (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r) :
    weight ell A B x y ≤ size L := by
  classical
  have hx := heightPhi_bound ell hN hr hL x
  have hy := heightPhi_bound ell hN hr hL y
  by_cases h : Light ell A B x y
  · simp only [weight,if_pos h]
    omega
  · by_cases h' : Light ell A B y x
    · simp only [weight,if_neg h,if_pos h']
      omega
    · simp [weight,h,h']

theorem potential_bound (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r) :
    heightPhi ell y ≤ heightPhi ell x + weight ell A B x y := by
  classical
  have hy := heightPhi_bound ell hN hr hL y
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  simp only [weight]
  split
  · omega
  · split
    · rename_i h
      have := light_increase hH h
      omega
    · omega

theorem tight_is_light (ell : Fin N → Fin N) (A B : Graph N)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (x y : Vertex N L r)
    (he : heightPhi ell y = heightPhi ell x + weight ell A B x y) :
    Light ell A B x y := by
  classical
  have hy := heightPhi_bound ell hN hr hL y
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  by_contra hn
  simp only [weight,if_neg hn] at he
  split at he
  · rename_i h
    have := light_increase hH h
    omega
  · omega

noncomputable def publicGraph {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) : Graph n := fun i j => by
  classical
  exact decide (Adj ell (label.symm i) (label.symm j))

theorem publicGraph_on {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (x y : Vertex N L r) :
    publicGraph label ell (label x) (label y) = true ↔ Adj ell x y := by
  simp [publicGraph]

theorem publicGraph_simple {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (hH : 0 < L*r) : simple (publicGraph label ell) := by
  classical
  constructor
  · intro i
    apply Bool.eq_false_iff.mpr
    simpa [publicGraph] using adj_irrefl ell hH (label.symm i)
  · intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [publicGraph,decide_eq_true_eq]
    exact adj_symm _ _ _

noncomputable def publicNet {n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) : Net n where
  g := publicGraph label ell
  ports i := (List.finRange n).filter (publicGraph label ell i)
  valid i := ⟨List.Nodup.filter _ (List.nodup_finRange n), by intro j; simp⟩

end Reach250.Gadget
