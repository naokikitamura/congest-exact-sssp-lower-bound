import Reach250.GadgetBatch

/-! The public partition of the r+1 relay records. The comparisons do
not inspect the other side's messages in the current block. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r)
  (ell : Fin N → Fin N) (A B : Graph N) (s : Fin N)
  (P : LocalProc) (w : Option Nat) (c : Coins (size L))

theorem owned_left_trace (B' : Graph N) (h : 1 < L) (b d : Nat) (hd : d ≤ L)
    (hr4 : 4 ≤ L*r) (hT : b*L+d ≤ L*r/4)
    (i : Fin (r+1)) (owner : i.val*L ≤ L*r/2)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A B' s P w c h u j) :
    trace hN hr hL ell A B s P w c h (b*L+d) i =
      trace hN hr hL ell A B' s P w c h (b*L+d) i := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A B' h (b*L) past
  have hreply := left_reply hN hr hL ell A B s P w c B' b d hd hb
    (hubLabel hN hr hL i) (hubDep hN hr hL i) (by rw [hubCol]; omega)
  unfold trace
  rw [hreply]

theorem owned_right_trace (A' : Graph N) (h : 1 < L) (b d : Nat) (hd : d ≤ L)
    (hr4 : 4 ≤ L*r) (hT : b*L+d ≤ L*r/4)
    (i : Fin (r+1)) (owner : L*r/2 < i.val*L)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A' B s P w c h u j) :
    trace hN hr hL ell A B s P w c h (b*L+d) i =
      trace hN hr hL ell A' B s P w c h (b*L+d) i := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A' B h (b*L) past
  have hreply := right_reply hN hr hL ell A B s P w c A' b d hd hb
    (hubLabel hN hr hL i) (hubDep hN hr hL i) (by unfold netRightCol; rw [hubCol]; omega)
  unfold trace
  rw [hreply]

theorem sink_selected (B' : Graph N) (h : 1 < L) (b : Nat)
    (hT : b*L < L*r)
    (past : ∀ u < b*L, ∀ j, trace hN hr hL ell A B s P w c h u j =
      trace hN hr hL ell A B' s P w c h u j) (t : Fin N) :
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B s) w c (b*L) (dst hN hr hL t)).answer =
    (localAt P (net hN hr hL ell) (init hN hr hL ell A B' s) w c (b*L) (dst hN hr hL t)).answer := by
  have hb := boundary_of_trace hN hr hL ell A B s P w c A B' h (b*L) past
  have hreply := left_reply hN hr hL ell A B s P w c B' b 0 (Nat.zero_le L) hb
    (dst hN hr hL t) (by simp [netDep,dst,outLabel,onTrack,dep])
    (by simpa [netCol,dst,outLabel,onTrack,col,exit,endCol] using hT)
  simpa only [Nat.add_zero] using congrArg NodeReply.answer hreply

end
end Reach250.Gadget
