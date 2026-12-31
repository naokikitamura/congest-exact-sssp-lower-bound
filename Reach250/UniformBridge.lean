import Reach285.DeterministicLaw
import Reach285.RecursiveSamples
import Reach285.ChildSampling
import Reach250.Transfer

/-! The public random table is a uniform seed, included in the analyst's
tagged laws but independent of the raw inputs and latent mark. -/
namespace Reach250.UniformBridge
open AtlasA Reach285 Reach285.RecGraph Reach285.OutputGap Reach285.Deterministic
open Reach285.ChildSampling
noncomputable section
open scoped Classical BigOperators

variable {Θ I J R Y : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype Y]

def seedKernel (R I J : Type) [Fintype I] [Fintype J] : LocalKernels R I J I J where
  f _ x := atom x
  g _ z := atom z
  f_law _ x := atom_law x
  g_law _ z := atom_law z

theorem seed_run (p : R → I → J → Y) (r : R) (u : I × J) :
    (seedKernel R I J).run p r u = atom (p r u.1 u.2) :=
  rectLaw_atom (p r) u.1 u.2

theorem seed_law_sum {U V : Type} [Fintype U] [DecidableEq V]
    (μ : U → ℝ) (f : U → R → V) (v : V) :
    law μ f v = ∑ x, μ x * (∑ seed : R, uniform R seed * atom (f x seed) v) := by
  unfold law
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (μ x * ·)
  simp only [uniform,atom,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

/-- Forget the latent mark and the seed and read a deterministic function
of the final transcript. The resulting law is precisely the positive-support
input experiment with a uniform independent seed. -/
theorem decode_obs (D : InputFamily Θ I J) (p : R → I → J → Y)
    (answer : Y → Bool) (z : Bool) :
    push (fun t : (Θ × R) × Y => answer t.2)
      (D.obs (seedKernel R I J) (uniform R) p z) =
    law (fun x : {x : Θ × I × J // 0 < fullLaw D z x} => fullLaw D z x.val)
      (fun x seed => answer (p seed x.val.2.1 x.val.2.2)) := by
  unfold InputFamily.obs
  rw [push_tagged_snd]
  simp_rw [push_mixture,seed_run,push_atom]
  funext b
  rw [seed_law_sum]
  let F := fun x : Θ × I × J => ∑ seed : R, uniform R seed * atom (answer (p seed x.2.1 x.2.2)) b
  change _ = ∑ x : {x : Θ × I × J // 0 < fullLaw D z x}, fullLaw D z x.val * F x.val
  rw [support_sum _ (fullLaw_law D z).nonneg F]
  unfold F mixture InputFamily.context fullLaw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro seed _
  ring

theorem countBound_prob {n T Q : Nat} (f : Table n T Q → Bool) (z : Bool)
    (E : Coins n → Prop) (h : CountBound T Q E ((2:ℚ)/3))
    (he : ∀ b, E (extend b) ↔ f b = z) :
    (7:ℝ)/12 < ((Finset.univ.filter fun b => f b = z).card : ℝ) /
      Fintype.card (Table n T Q) := by
  let e : {b : Table n T Q // E (extend b)} ≃ {b : Table n T Q // f b = z} :=
    { toFun := fun b => ⟨b.val,(he _).mp b.property⟩
      invFun := fun b => ⟨b.val,(he _).mpr b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold CountBound at h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card (α := Table n T Q),
      Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hr : (0:ℝ) < Fintype.card (Table n T Q) := by
    exact_mod_cast (Fintype.card_pos (α := Table n T Q))
  have h' : (2:ℝ)/3 * Fintype.card (Table n T Q) ≤
      ((Finset.univ.filter fun b => f b = z).card : ℝ) := by
    have he := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at he
    exact he
  apply (lt_div_iff₀ hr).mpr
  linarith

/-- If a support-wise experiment has the required accuracy, the observed
law cannot have TV at most 1/6. The guessing rule sees only the trace. -/
theorem obs_gap [Nonempty R] (D : InputFamily Θ I J) (p : R → I → J → Y)
    (answer : Y → Bool)
    (ok : ∀ (z : Bool) (x : {x : Θ × I × J // 0 < fullLaw D z x}),
      (7:ℝ)/12 < ((Finset.univ.filter fun seed => answer (p seed x.val.2.1 x.val.2.2) = z).card : ℝ) /
        Fintype.card R) :
    (1:ℝ)/6 < tv (D.obs (seedKernel R I J) (uniform R) p false)
      (D.obs (seedKernel R I J) (uniform R) p true) := by
  let f := fun z (x : {x : Θ × I × J // 0 < fullLaw D z x}) => fullLaw D z x.val
  let g := fun z (x : {x : Θ × I × J // 0 < fullLaw D z x}) (seed : R) =>
    answer (p seed x.val.2.1 x.val.2.2)
  have hm (z : Bool) : ∑ x, f z x = 1 := by
    have h := support_sum (fullLaw D z) (fullLaw_law D z).nonneg (fun _ => 1)
    simpa only [mul_one] using h.trans (by simpa only [mul_one] using (fullLaw_law D z).mass)
  have hlo := tv_gt_sixth (f false) (f true) (g false) (g true) id
    (fun x => x.property.le) (fun x => x.property.le) (hm false) (hm true) (ok false) (ok true)
  have hle := tv_push (fun t : (Θ × R) × Y => answer t.2)
    (D.obs (seedKernel R I J) (uniform R) p false) (D.obs (seedKernel R I J) (uniform R) p true)
  rw [decode_obs D p answer false,decode_obs D p answer true] at hle
  exact hlo.trans_le hle

end
end Reach250.UniformBridge
