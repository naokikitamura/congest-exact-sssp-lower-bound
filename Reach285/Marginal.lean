import Reach285.OutputGap

/-! The analyst may include the latent variable in the compared laws at the
root. The protocol never receives this variable. -/
namespace Reach285
noncomputable section
namespace OutputGap

variable {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype R]
  [DecidableEq Z]

def push (f : Y → Z) (p : Y → ℝ) (z : Z) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => f y = z), p y

theorem tv_push [Fintype Z] (f : Y → Z) (p q : Y → ℝ) :
    tv (push f p) (push f q) ≤ tv p q := by
  unfold tv push
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ z, ∑ y ∈ Finset.univ.filter (fun y => f y = z), |p y - q y| := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f (fun y => |p y - q y|)

theorem push_law [DecidableEq Y] (μ : X → ℝ) (g : X → R → Y) (f : Y → Z) :
    push f (law μ g) = law μ (fun x r => f (g x r)) := by
  funext z
  rw [push, law_event]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, law]

/-- Common mixing weights: TV of the joint laws is average conditional TV. -/
theorem tv_joint (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (p q : X → Y → ℝ) :
    tv (fun u : X × Y => μ u.1 * p u.1 u.2) (fun u => μ u.1 * q u.1 u.2) =
      ∑ x, μ x * tv (p x) (q x) := by
  unfold tv
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [← mul_sub, abs_mul, abs_of_nonneg (hμ x), ← Finset.mul_sum, mul_div_assoc]

end OutputGap

end
end Reach285
