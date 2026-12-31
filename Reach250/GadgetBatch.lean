import Reach250.GadgetResult
import Reach250.BlockCompare

/-! The two-run comparison theorem instantiated with the public network.
Only the boundary traces from preceding completed blocks are hypotheses. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
  (ell : Fin N → Fin N) (A B : Graph N) (s : Fin N)

def init : Fin (size L) → Bits :=
  weightedInput (net hN hr hL ell) netId (weights hN hr hL ell A B)
    [1,netId (src hN hr hL s)]

def hubLabel (i : Fin (r+1)) : Fin (size L) :=
  vertexLabel hN hr hL (hub (L_pos hN hr hL) i)

def firstLabel (h : 1 < L) (i : Fin (r+1)) : Fin (size L) :=
  vertexLabel hN hr hL (firstSpoke h i)

theorem hubDep (i : Fin (r+1)) :
    netDep hN hr hL (hubLabel hN hr hL i) = 0 := by
  simp [netDep, hubLabel, hub, dep, spoke]

theorem hubCol (i : Fin (r+1)) :
    netCol hN hr hL (hubLabel hN hr hL i) = i.val*L := by
  simp [netCol, hubLabel, hub, col, spoke]

theorem boundary_labels (h : 1 < L) (i j : Fin (size L))
    (hi : 0 < netDep hN hr hL i) (hj : netDep hN hr hL j = 0)
    (he : j ∈ (net hN hr hL ell).ports i) :
    ∃ a, j = hubLabel hN hr hL a ∧ i = firstLabel hN hr hL h a := by
  have he' := ((net hN hr hL ell).valid i).2 j |>.mp he
  have ha : Adj ell ((vertexLabel hN hr hL).symm i) ((vertexLabel hN hr hL).symm j) := by
    simpa [net,publicNet,publicGraph] using he'
  obtain ⟨a, hja, hia⟩ := positive_boundary h hj hi (adj_reverse ell _ _ ha)
  refine ⟨a,?_,?_⟩
  · apply (vertexLabel hN hr hL).symm.injective
    simpa [hubLabel] using hja
  · apply (vertexLabel hN hr hL).symm.injective
    simpa [firstLabel] using hia

variable (P : LocalProc) (w : Option Nat) (c : Coins (size L))

def trace (h : 1 < L) (τ : Nat) (i : Fin (r+1)) : Bits :=
  delivered (net hN hr hL ell) w (hubLabel hN hr hL i) (firstLabel hN hr hL h i)
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c τ (hubLabel hN hr hL i))

/-- Equality of exactly the relay-to-spoke records suffices for equality
of every entering central message, even including the padding leaves. -/
theorem boundary_of_trace (A' B' : Graph N) (h : 1 < L) (τ : Nat)
    (he : ∀ u < τ, ∀ i, trace hN hr hL ell A B s P w c h u i =
      trace hN hr hL ell A' B' s P w c h u i) :
    BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A' B' s) (w := w) (c := c)
      (netDep hN hr hL) τ := by
  intro u hu i hi j hj h0
  obtain ⟨a,rfl,rfl⟩ := boundary_labels hN hr hL ell h i j hi h0 hj
  exact he u hu a

theorem left_reply (B' : Graph N) (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A B' s) (w := w) (c := c)
      (netDep hN hr hL) (b*L))
    (i : Fin (size L)) (hi : netDep hN hr hL i = 0)
    (hzone : netCol hN hr hL i+b*L+d < L*r) :
    localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L+d) i =
    localAt P (net hN hr hL ell) (init hN hr hL ell A B' s) w c (b*L+d) i := by
  apply known_in_block (netDep hN hr hL) (netCol hN hr hL) (L_pos hN hr hL)
    (net_dep_step hN hr hL ell) (fun i j he h1 h2 => (net_col_step hN hr hL ell i j he h1 h2).1)
    ?_ b d hd htrace i hi hzone
  intro j hj
  rcases hj with hj|hj
  · exact initial_centre_congr hN hr hL ell A B A B' s j hj
  · exact initial_left_congr hN hr hL ell A B B' s j (by omega)

theorem right_reply (A' : Graph N) (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net hN hr hL ell)
      (x := init hN hr hL ell A B s) (y := init hN hr hL ell A' B s) (w := w) (c := c)
      (netDep hN hr hL) (b*L))
    (i : Fin (size L)) (hi : netDep hN hr hL i = 0)
    (hzone : netRightCol hN hr hL i+b*L+d < L*r) :
    localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L+d) i =
    localAt P (net hN hr hL ell) (init hN hr hL ell A' B s) w c (b*L+d) i := by
  apply known_in_block (netDep hN hr hL) (netRightCol hN hr hL) (L_pos hN hr hL)
    (net_dep_step hN hr hL ell) (fun i j he h1 h2 => (net_col_step hN hr hL ell i j he h1 h2).2)
    ?_ b d hd htrace i hi hzone
  intro j hj
  rcases hj with hj|hj
  · exact initial_centre_congr hN hr hL ell A B A' B s j hj
  · apply initial_right_congr hN hr hL ell A B A' s j
    unfold netRightCol at hj
    omega

end
end Reach250.Gadget
