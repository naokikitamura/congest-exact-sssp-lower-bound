import Reach250.SharedLayers
import Reach250.Scaling

/-! A single construction, with the root tree's public layers, its own
raw samples and the fixed labels of the CONGEST network. -/
namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Gadget Reach250.Shared Reach250.Scaling
noncomputable section

variable (k : Nat) (hk : 1 ≤ k)

private theorem rootN_pos : 1 ≤ nRoot k := N_pos k
private theorem rootL_eq : L k = nRoot k*r k := rfl

def rootNet : Net (n k) :=
  net (rootN_pos k) (r_pos k) (rootL_eq k) (rootLayer k hk)

def rootWeight (a : AliceRaw k) (b : BobRaw k) : Fin (n k) → Fin (n k) → Nat :=
  weights (rootN_pos k) (r_pos k) (rootL_eq k) (rootLayer k hk) (rootLeft k hk a) (rootRight k hk b)

def rootSSSPSource : Fin (n k) := src (rootN_pos k) (r_pos k) (rootL_eq k) (rootSource k hk)
def rootSSSPSink : Fin (n k) := dst (rootN_pos k) (r_pos k) (rootL_eq k) (rootSink k hk)
def rootTarget : Nat := RecGraph.length (rootTree k).shape*(H k+1)+H k

theorem rootUnion (a : AliceRaw k) (b : BobRaw k) :
    unionGraph (rootLeft k hk a) (rootRight k hk b) = rootGraph k hk a b := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [unionGraph, Bool.or_eq_true]
  exact (rootGraph_union k hk a b i j).symm

theorem rootNet_legal (a : AliceRaw k) (b : BobRaw k) :
    simple (rootNet k hk).g ∧ connected (rootNet k hk).g ∧
    diameter (rootNet k hk).g ≤ 4*L k ∧ weightsOK 1 (rootNet k hk).g (rootWeight k hk a b) :=
  ⟨net_simple (rootN_pos k) (r_pos k) (rootL_eq k) _,net_connected (rootN_pos k) (r_pos k) (rootL_eq k) _,
    net_diameter (rootN_pos k) (r_pos k) (rootL_eq k) _,net_weightsOK (rootN_pos k) (r_pos k) (rootL_eq k) _ _ _⟩

theorem rootDistance_iff (a : AliceRaw k) (b : BobRaw k) :
    weightedDist (rootNet k hk).g (rootWeight k hk a b) (rootSSSPSource k hk) (rootSSSPSink k hk)
      = rootTarget k ↔ reachable (rootGraph k hk a b) (rootSource k hk) (rootSink k hk) := by
  have h := net_distance_iff (rootN_pos k) (r_pos k) (L := L k) (rootL_eq k) (rootLayer k hk)
    (rootLeft k hk a) (rootRight k hk b) (rootSource k hk) (rootSink k hk)
    (rootLayer_source k hk) (by rw [rootUnion k hk a b]; exact rootGraph_layer k hk a b)
  rw [rootLayer_sink, rootUnion k hk a b] at h
  exact h

theorem rootSample_distance (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z) :
    weightedDist (rootNet k hk).g (rootWeight k hk x.val.2.1 x.val.2.2)
      (rootSSSPSource k hk) (rootSSSPSink k hk) = rootTarget k ↔ z = true :=
  (rootDistance_iff k hk _ _).trans (rootGraph_correct k hk z x)

end
end Reach250.Root
