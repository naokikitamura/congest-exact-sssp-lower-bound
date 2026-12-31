import Reach250.GadgetLayout
import Reach250.Decision

/-! The concrete network meets every structural hypothesis of TCS6555.
The distance equality decides the original directed reachability problem. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
    (ell : Fin N → Fin N) (A B : Graph N)

def net : Net (size L) := publicNet (vertexLabel hN hr hL) ell
def weights : Fin (size L) → Fin (size L) → Nat := liftWeight (vertexLabel hN hr hL) ell A B
def src (s : Fin N) : Fin (size L) := inLabel (vertexLabel hN hr hL) s false
def dst (t : Fin N) : Fin (size L) := outLabel (vertexLabel hN hr hL) t false

include hN hr hL in
theorem L_pos : 0 < L := by rw [hL]; exact Nat.mul_pos hN hr
include hN hr hL in
theorem H_pos : 0 < L*r := Nat.mul_pos (L_pos hN hr hL) hr

include hN hr hL in
theorem size_ge_two : 2 ≤ size L := by
  have hp : 1 ≤ L := L_pos hN hr hL
  have hm : 1 ≤ L^2 := Nat.one_le_pow _ _ hp
  unfold size
  omega

theorem net_simple : simple (net hN hr hL ell).g :=
  publicGraph_simple _ _ (H_pos hN hr hL)

theorem net_connected : connected (net hN hr hL ell).g :=
  public_connected ell _ (L_pos hN hr hL)

theorem net_diameter : diameter (net hN hr hL ell).g ≤ 4*L :=
  public_diameter ell _ (L_pos hN hr hL)

theorem net_weightsOK : weightsOK 1 (net hN hr hL ell).g (weights hN hr hL ell A B) := by
  intro i j _
  constructor
  · exact weight_symm ell A B _ _ (H_pos hN hr hL)
  · rw [pow_one]
    exact weight_le ell A B hN hr hL ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j)

theorem net_distance_iff (s t : Fin N) (hs : (ell s).val = 0)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1) :
    weightedDist (net hN hr hL ell).g (weights hN hr hL ell A B)
      (src hN hr hL s) (dst hN hr hL t) = (ell t).val*(L*r+1)+L*r ↔
      reachable (unionGraph A B) s t := by
  exact distanceTest (vertexLabel hN hr hL) ell A B hN hr hL s t hs hl
    (net_connected hN hr hL ell)

def netId (i : Fin (size L)) : Nat := i.val+1

theorem net_idOK : idOK (netId (L := L)) :=
  id_succ_ok (size L)

def netDep (i : Fin (size L)) : Nat := dep ((vertexLabel hN hr hL).symm i)
def netCol (i : Fin (size L)) : Nat := col ((vertexLabel hN hr hL).symm i)
def netRightCol (i : Fin (size L)) : Nat := L*r-netCol hN hr hL i

theorem net_dep_step (i j : Fin (size L)) (he : j ∈ (net hN hr hL ell).ports i) :
    netDep hN hr hL i ≤ netDep hN hr hL j+1 := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  exact (adj_depth ha).1

theorem net_col_step (i j : Fin (size L)) (he : j ∈ (net hN hr hL ell).ports i)
    (hi : netDep hN hr hL i < L) (hj : netDep hN hr hL j < L) :
    netCol hN hr hL j ≤ netCol hN hr hL i+1 ∧
    netRightCol hN hr hL j ≤ netRightCol hN hr hL i+1 := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  have hc := adj_col ha hi hj
  have hci := col_le ((vertexLabel hN hr hL).symm i)
  have hcj := col_le ((vertexLabel hN hr hL).symm j)
  have h1 := hc.1
  unfold netRightCol netCol
  exact ⟨hc.2,by omega⟩

theorem initial_left_congr (B' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : netCol hN hr hL i ≠ L*r) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B')
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact weight_left_congr ell A B B' _ _ hi

theorem initial_right_congr (A' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : netCol hN hr hL i ≠ 0) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A' B)
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact weight_right_congr ell A A' B _ _ hi

theorem initial_centre_congr (A' B' : Graph N) (s : Fin N) (i : Fin (size L))
    (hi : 0 < netDep hN hr hL i) :
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
      [1,netId (src hN hr hL s)] i =
    weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A' B')
      [1,netId (src hN hr hL s)] i := by
  apply weightedInput_congr
  intro j _
  exact central_weight_congr ell A A' B B' _ _ hi

end
end Reach250.Gadget
