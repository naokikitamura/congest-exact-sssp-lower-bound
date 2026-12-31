import Reach250.GadgetTopology

/-! Tight walks along one track, between its endpoints, and across
one owned input arc. The final abstract distance equivalence requires
connectedness of the public graph, proved separately. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

variable {N L r n : Nat} (label : Vertex N L r ≃ Fin n)
    (ell : Fin N → Fin N) (A B : Graph N)

def liftWeight (i j : Fin n) : Nat := weight ell A B (label.symm i) (label.symm j)
def liftPhi (i : Fin n) : Nat := heightPhi ell (label.symm i)
def inLabel (v : Fin N) (side : Bool) : Fin n := label (onTrack (entry v side))
def outLabel (v : Fin N) (side : Bool) : Fin n := label (onTrack (exit v side))
def project (s : Fin N) (i : Fin n) : Fin N :=
  match label.symm i with
  | .inl x => x.1
  | .inr _ => s

def unionGraph (i j : Fin N) : Bool := A i j || B i j

theorem tight_light {x y : Vertex N L r} (hh : 0 < L*r)
    (he : Light ell A B x y) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell) (label x) (label y) := by
  classical
  apply tight_prepend (publicGraph_on label ell x y |>.mpr (Or.inl (light_forward he))) _ (tight_refl _)
  simp only [liftWeight,liftPhi,Equiv.symm_apply_apply,weight,if_pos he]
  have := light_increase hh he
  omega

theorem row_false (hh : 0 < L*r) (v : Fin N) (j : Fin (L*r+1)) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (label (onTrack (v,false,0))) (label (onTrack (v,false,j))) := by
  induction j using Fin.induction with
  | zero => exact tight_refl _
  | succ j ih =>
    exact tight_trans ih (tight_light label ell A B hh ⟨TrackForward.rowFalse v j,Or.inl rfl⟩)

theorem row_true (hh : 0 < L*r) (v : Fin N) (j : Fin (L*r+1)) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (label (onTrack (v,true,j))) (label (onTrack (v,true,0))) := by
  induction j using Fin.induction with
  | zero => exact tight_refl _
  | succ j ih =>
    exact tight_trans (tight_light label ell A B hh (x := onTrack (v,true,j.succ)) (y := onTrack (v,true,j.castSucc)) ⟨TrackForward.rowTrue v j,Or.inl rfl⟩) ih

theorem move_side (hh : 0 < L*r) (v : Fin N) (a b : Bool) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (inLabel label v a) (outLabel label v b) := by
  cases a <;> cases b
  · exact tight_light label ell A B hh ⟨TrackForward.vertical v false,Or.inl rfl⟩
  · exact row_false label ell A B hh v (Fin.last _)
  · exact row_true label ell A B hh v (Fin.last _)
  · exact tight_light label ell A B hh ⟨TrackForward.vertical v true,Or.inl rfl⟩

theorem layer_route (hh : 0 < L*r) {u v : Fin N}
    (hl : (ell v).val = (ell u).val+1) (side : Bool)
    (he : (if side then B u v else A u v) = true) :
    Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (outLabel label u side) (inLabel label v side) := by
  exact tight_light label ell A B hh
    ⟨TrackForward.advance u v side hl,Or.inr he⟩

theorem route (hh : 0 < L*r)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1)
    (u v : Fin N) (he : unionGraph A B u v = true) (side : Bool) :
    ∃ side', Tight (publicGraph label ell) (liftWeight label ell A B) (liftPhi label ell)
      (inLabel label u side) (inLabel label v side') := by
  have h := hl u v he
  rcases Bool.or_eq_true_iff.mp he with hA|hB
  · exact ⟨false,tight_trans (move_side label ell A B hh u side false)
      (layer_route label ell A B hh h false hA)⟩
  · exact ⟨true,tight_trans (move_side label ell A B hh u side true)
      (layer_route label ell A B hh h true hB)⟩

theorem project_light (s : Fin N) {x y : Vertex N L r} (he : Light ell A B x y) :
    project label s (label x) = project label s (label y) ∨
      unionGraph A B (project label s (label x)) (project label s (label y)) = true := by
  rcases x with x|x <;> rcases y with y|y
  · simp only [project,Equiv.symm_apply_apply]
    rcases LightTrack.projects he with h|h|h
    · exact Or.inl h
    · exact Or.inr (by simp [unionGraph,h])
    · exact Or.inr (by simp [unionGraph,h])
  all_goals exact False.elim he

theorem distanceTest (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) (s t : Fin N)
    (hs : (ell s).val = 0)
    (hl : ∀ u v, unionGraph A B u v = true → (ell v).val = (ell u).val+1)
    (hc : connected (publicGraph label ell)) :
    weightedDist (publicGraph label ell) (liftWeight label ell A B)
      (inLabel label s false) (outLabel label t false) = (ell t).val*(L*r+1)+L*r ↔
      reachable (unionGraph A B) s t := by
  have hH : 0 < L*r := Nat.mul_pos (by rw [hL]; exact Nat.mul_pos hN hr) hr
  have ht : liftPhi label ell (outLabel label t false) = (ell t).val*(L*r+1)+L*r := by
    simpa [liftPhi,outLabel,onTrack,heightPhi] using (phi_exit (H := L*r) ell t false)
  rw [← ht]
  apply dist_iff_reachable (project label s) (inLabel label) hc
  · simp [liftPhi,inLabel,onTrack,heightPhi,phi_entry,hs]
  · simp [project,inLabel,onTrack,entry]
  · simp [project,outLabel,onTrack,exit]
  · intro i j _
    exact potential_bound ell A B hN hr hL (label.symm i) (label.symm j)
  · intro i j _ he
    have h := tight_is_light ell A B hN hr hL (label.symm i) (label.symm j) he
    simpa only [Equiv.apply_symm_apply] using project_light label ell A B s h
  · exact route label ell A B hH hl
  · intro side
    exact move_side label ell A B hH t side false

end
end Reach250.Gadget
