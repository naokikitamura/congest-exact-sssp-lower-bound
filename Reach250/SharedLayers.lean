import Reach285.ConcreteSamples

/-! The public layer map required by the CONGEST reduction is obtained
from the same quotient and root distributions as the communication bound.
In particular there is no new graph generator. -/
namespace Reach250.Shared
open Reach285 Reach285.RecGraph AtlasA
noncomputable section

theorem length_le_height (T : InputTree) :
    RecGraph.length T.shape ≤ 16*4^T.height := by
  induction T with
  | leaf d => simp [InputTree.shape,RecGraph.length,InputTree.height]
  | fork A B ha hb =>
    have hA := Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (le_max_left A.height B.height))
    have hB := Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (le_max_right A.height B.height))
    have hp : 0 < (4:Nat)^max A.height B.height := Nat.pow_pos (by decide)
    simp only [InputTree.shape,RecGraph.length,InputTree.height,pow_succ]
    omega

theorem root_length_lt (k : Nat) (hk : 1 ≤ k) :
    RecGraph.length (rootTree k).shape < nRoot k := by
  calc
    _ ≤ 16*4^(rootTree k).height := length_le_height _
    _ ≤ 16*4^(4*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (root_tree_height k))
    _ = 2^(4+8*k) := by
      rw [show (4:Nat) = 2^2 by decide, ← pow_mul, show (16:Nat) = 2^4 by decide, ← pow_add]
      congr 1 <;> omega
    _ < nRoot k := by
      unfold nRoot
      exact Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (by omega)

def rootLayer (k : Nat) (hk : 1 ≤ k) (i : Fin (nRoot k)) : Fin (nRoot k) :=
  ⟨layer (rootTree k).shape
      (decodeVertex H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk) i).val.1,
    (layer_le _ _).trans_lt (root_length_lt k hk)⟩

theorem rootLayer_source (k : Nat) (hk : 1 ≤ k) :
    (rootLayer k hk (rootSource k hk)).val = 0 := by
  have h := decode_on H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk)
    (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (start (rootTree k).shape))
  calc
    _ = layer (rootTree k).shape
        (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (start (rootTree k).shape)).val.1 :=
      congrArg (fun x => layer (rootTree k).shape x.val.1) h
    _ = 0 := by
      change layer _ (place _ (start _)) = 0
      rw [place_start]
      exact layer_start _

theorem rootLayer_sink (k : Nat) (hk : 1 ≤ k) :
    (rootLayer k hk (rootSink k hk)).val = RecGraph.length (rootTree k).shape := by
  have h := decode_on H0_pos rootFibres (rootTree k).shape (nRoot k) (root_fits k hk)
    (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (finish (rootTree k).shape))
  calc
    _ = layer (rootTree k).shape
        (physical H0_pos rootFibres (rootTree k).shape (Geo.root 128) (finish (rootTree k).shape)).val.1 :=
      congrArg (fun x => layer (rootTree k).shape x.val.1) h
    _ = _ := by
      change layer _ (place _ (finish _)) = _
      rw [place_finish]
      exact layer_finish _

abbrev AliceRaw (k : Nat) := Raw (Dir H0) candidates0 true (rootTree k).shape
abbrev BobRaw (k : Nat) := Raw (Dir H0) candidates0 false (rootTree k).shape

def rootGraph (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k) : Graph (nRoot k) :=
  graph H0_pos rootFibres (rootTree k).shape _ (root_fits k hk) a b

def rootLeft (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) : Graph (nRoot k) :=
  graphOf H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)
    (leftArc H0_pos rootFibres (rootTree k).shape (Geo.root 128) a)

def rootRight (k : Nat) (hk : 1 ≤ k) (b : BobRaw k) : Graph (nRoot k) :=
  graphOf H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)
    (rightArc H0_pos rootFibres (rootTree k).shape (Geo.root 128) b)

theorem rootGraph_union (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k)
    (i j : Fin (nRoot k)) :
    rootGraph k hk a b i j = true ↔ rootLeft k hk a i j = true ∨ rootRight k hk b i j = true := by
  simp only [rootGraph,rootLeft,rootRight,graph,graphOf,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    rcases h with h|h
    · exact Or.inl ⟨x,y,h,hx,hy⟩
    · exact Or.inr ⟨x,y,h,hx,hy⟩
  · rintro (⟨x,y,h,hx,hy⟩|⟨x,y,h,hx,hy⟩)
    · exact ⟨x,y,Or.inl h,hx,hy⟩
    · exact ⟨x,y,Or.inr h,hx,hy⟩

theorem rootGraph_layer (k : Nat) (hk : 1 ≤ k) (a : AliceRaw k) (b : BobRaw k)
    (i j : Fin (nRoot k)) (he : rootGraph k hk a b i j = true) :
    (rootLayer k hk j).val = (rootLayer k hk i).val+1 := by
  exact (decode_step H0_pos rootFibres (rootTree k).shape _ (root_fits k hk) a b i j he).layer_step

theorem rootGraph_correct (k : Nat) (hk : 1 ≤ k) (z : Bool)
    (x : Support H0_pos candidates_pos (rootTree k) z) :
    reachable (rootGraph k hk x.val.2.1 x.val.2.2) (rootSource k hk) (rootSink k hk) ↔ z = true :=
  (rootSamples k hk z).correct x

end
end Reach250.Shared
