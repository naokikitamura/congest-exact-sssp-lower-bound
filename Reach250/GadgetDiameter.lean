import Reach250.GadgetRoute

/-! Count unweighted hops on the public topology. Heavy edges are
included: they transmit messages just like the light edges. -/
namespace Reach250.Gadget
open AtlasA
noncomputable section

inductive Hops {V : Type} (E : V → V → Prop) : V → V → Nat → Prop
  | refl (v : V) : Hops E v v 0
  | step {u v w : V} {q : Nat} : E u v → Hops E v w q → Hops E u w (q+1)

namespace Hops
variable {V : Type} {E : V → V → Prop} {u v w : V} {p q : Nat}

theorem one (h : E u v) : Hops E u v 1 := .step h (.refl v)

theorem trans (h : Hops E u v p) (g : Hops E v w q) : Hops E u w (p+q) := by
  induction h with
  | refl => simpa using g
  | step he hh ih => simpa only [Nat.add_right_comm] using Hops.step he (ih g)

theorem reverse (hs : ∀ x y, E x y → E y x) (h : Hops E u v p) : Hops E v u p := by
  induction h with
  | refl => exact .refl _
  | step he _ ih => exact ih.trans (Hops.one (hs _ _ he))

theorem to_walk {n : Nat} (g : Graph n) (f : V → Fin n)
    (hE : ∀ x y, E x y → g (f x) (f y) = true) (h : Hops E u v p) :
    ∃ xs, walk g (f u) (f v) xs ∧ xs.length = p := by
  induction h with
  | refl => exact ⟨[],⟨rfl,.singleton _⟩,rfl⟩
  | step he _ ih =>
    obtain ⟨xs,hw,hl⟩ := ih
    refine ⟨_ :: xs,⟨?_,List.isChain_cons_cons.mpr ⟨hE _ _ he,hw.2⟩⟩,by simp [hl]⟩
    simpa only [List.getLast?_cons_cons] using hw.1
end Hops

variable {N L r : Nat} (ell : Fin N → Fin N)

theorem adj_reverse (x y : Vertex N L r) (h : Adj (L := L) (r := r) ell x y) : Adj (L := L) (r := r) ell y x :=
  (adj_symm ell x y).mp h

theorem column_next (v : Fin N) (b : Bool) (j : Fin (L*r)) :
    Adj (L := L) (r := r) ell (onTrack (L := L) (r := r) (v,b,j.castSucc)) (onTrack (L := L) (r := r) (v,b,j.succ)) := by
  cases b
  · exact Or.inl (.track (.rowFalse v j))
  · exact Or.inr (.track (.rowTrue v j))

theorem column_path (v : Fin N) (b : Bool) (a q : Nat) (h : a+q ≤ L*r) :
    Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,⟨a,by omega⟩))
      (onTrack (L := L) (r := r) (v,b,⟨a+q,by omega⟩)) q := by
  induction q with
  | zero => exact .refl _
  | succ q ih =>
    have hp := ih (by omega)
    let j : Fin (L*r) := ⟨a+q,by omega⟩
    exact hp.trans (Hops.one (column_next ell v b j))

theorem spoke_path (i : Fin (r+1)) (d : Fin L) :
    Hops (Adj (L := L) (r := r) ell) (spoke i d) centre (L-d.val) := by
  generalize hq : L-d.val = q
  induction q using Nat.strong_induction_on generalizing d with
  | h q ih =>
    by_cases he : d.val+1 = L
    · have h : q = 1 := by omega
      subst q
      rw [show L-d.val = 1 by omega]
      exact Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.spokeEnd i d he))
    · let e : Fin L := ⟨d.val+1,by omega⟩
      have hlt : L-e.val < q := by dsimp [e]; omega
      have hp := ih (L-e.val) hlt e rfl
      have h := Hops.step (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.spokeStep i d e rfl) : Adj (L := L) (r := r) ell (spoke i d) (spoke i e)) hp
      have hq' : L-e.val+1 = q := by dsimp [e]; omega
      rwa [hq'] at h

theorem branch_path (b : Bool) (d : Fin (2*L)) :
    Hops (Adj (L := L) (r := r) ell) centre (branch b d) (d.val+1) := by
  generalize hq : d.val = q
  induction q generalizing d with
  | zero =>
    exact Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.branchStart b d hq))
  | succ q ih =>
    let e : Fin (2*L) := ⟨q,by omega⟩
    have hp := ih e rfl
    have h := hp.trans (Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.branchStep b e d hq) : Adj (L := L) (r := r) ell (branch b e) (branch b d)))
    simpa [e,hq,Nat.add_assoc] using h

theorem track_centre (hL : 0 < L) (x : Track N (L*r)) :
    ∃ q ≤ 2*L, Hops (Adj (L := L) (r := r) ell) (onTrack x) centre q := by
  rcases x with ⟨v,b,j⟩
  have hj := j.isLt
  let i : Fin (r+1) := ⟨j.val/L, (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.add_mul,one_mul,Nat.mul_comm r L]; omega)⟩
  let d : Fin L := ⟨0,hL⟩
  have hbase : i.val*L ≤ j.val := Nat.div_mul_le_self _ _
  have hmod : j.val-i.val*L < L := by
    have hm := Nat.mod_lt j.val hL
    have he := Nat.mod_add_div j.val L
    dsimp [i]
    rw [Nat.mul_comm L (j.val/L)] at he
    omega
  let base : Fin (L*r+1) := ⟨i.val*L,by omega⟩
  have hp := column_path (L := L) (r := r) ell v b (i.val*L) (j.val-i.val*L) (by omega)
  have heq : (⟨i.val*L+(j.val-i.val*L),by omega⟩ : Fin (L*r+1)) = j := Fin.ext (by change i.val*L+(j.val-i.val*L) = j.val; omega)
  rw [heq] at hp
  have hto : Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,j)) (onTrack (L := L) (r := r) (v,b,base)) (j.val-i.val*L) :=
    hp.reverse (adj_reverse ell)
  have hhub : Hops (Adj (L := L) (r := r) ell) (onTrack (L := L) (r := r) (v,b,base)) (spoke i d) 1 :=
    Hops.one (E := Adj (L := L) (r := r) ell) (Or.inl (Forward.relay _ i d rfl rfl))
  have hsp := spoke_path ell i d
  refine ⟨(j.val-i.val*L)+1+(L-d.val),by dsimp [d]; omega,hto.trans (hhub) |>.trans hsp⟩

theorem centre_bound (hL : 0 < L) (x : Vertex N L r) :
    ∃ q ≤ 2*L, Hops (Adj (L := L) (r := r) ell) x centre q := by
  rcases x with x|⟨⟨i,d⟩|⟨⟨b,d⟩|⟨u|i⟩⟩⟩
  · exact track_centre ell hL x
  · exact ⟨L-d.val,by omega,spoke_path ell i d⟩
  · exact ⟨d.val+1,by have := d.isLt; omega,(branch_path (r := r) ell b d).reverse (adj_reverse ell)⟩
  · cases u
    exact ⟨0,by omega,.refl _⟩
  · exact ⟨1,by omega,Hops.one (E := Adj (L := L) (r := r) ell) (Or.inr (Forward.leafEdge i))⟩

variable {n : Nat} (label : Vertex N L r ≃ Fin n)

theorem walk_bound (hL : 0 < L) (i j : Fin n) :
    ∃ xs, walk (publicGraph label ell) i j xs ∧ xs.length ≤ 4*L := by
  obtain ⟨p,hp,h⟩ := centre_bound ell hL (label.symm i)
  obtain ⟨q,hq,g⟩ := centre_bound ell hL (label.symm j)
  have h := h.trans (g.reverse (adj_reverse ell))
  obtain ⟨xs,hx,he⟩ := h.to_walk (publicGraph label ell) label
    (fun x y h => (publicGraph_on label ell x y).mpr h)
  simp only [Equiv.apply_symm_apply] at hx
  exact ⟨xs,hx,by omega⟩

theorem public_connected (hL : 0 < L) : connected (publicGraph label ell) := by
  intro i j
  obtain ⟨xs,hx,_⟩ := walk_bound ell label hL i j
  exact ⟨xs,hx⟩

theorem public_diameter (hL : 0 < L) : diameter (publicGraph label ell) ≤ 4*L := by
  unfold diameter
  apply csSup_le
  · exact ⟨_,label centre,label centre,rfl⟩
  · rintro d ⟨i,j,rfl⟩
    obtain ⟨xs,hx,hl⟩ := walk_bound ell label hL i j
    exact (Nat.sInf_le ⟨xs,hx,rfl⟩ : distance (publicGraph label ell) i j ≤ xs.length).trans hl

end
end Reach250.Gadget
