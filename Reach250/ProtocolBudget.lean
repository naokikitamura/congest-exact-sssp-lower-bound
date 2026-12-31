import Reach250.BlockProtocol
import Reach250.Scaling
import Reach285.RootError

/-! The padded alphabets have a slightly larger width than the minimal
ownership partition. Charge every slot in every round, including padding. -/
namespace Reach250.Budget
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Fixed Reach250.Block
noncomputable section

theorem padded_records_fit (k W : Nat) (hk : 12 ≤ k) (hw : W+1 ≤ r k) :
    (2*width (L k) (r k) W+1)*r k ≤ N k*2^(8192*k) := by
  have hr : 8 ≤ r k := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 3 ≤ k by omega)
  have hp : 1 ≤ N k*(r k)^3 := Nat.mul_pos (N_pos k) (Nat.pow_pos (r_pos k))
  have hwidth : width (L k) (r k) W ≤ 2*(N k*(r k)^3) := by
    unfold width L
    calc
      _ ≤ r k*(2*r k)*(N k*r k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hw (by omega))
      _ = _ := by ring
  calc
    _ ≤ (4*(N k*(r k)^3)+1)*r k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (5*(N k*(r k)^3))*r k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (r k*(N k*(r k)^3))*r k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = N k*(r k)^5 := by ring
    _ ≤ N k*(r k)^8192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r_pos k) (by decide))
    _ = _ := by unfold r; rw [← pow_mul, Nat.mul_comm k 8192]

theorem eventual_parameters (B K c : Nat) :
    ∃ k₀, ∀ k ≥ k₀, 12 ≤ k ∧
      (∀ D ≤ 4*L k, K*(Nat.sqrt (n k)+D)*logSize (n k)^c ≤ T k) ∧
      B*logSize (n k)+1 ≤ r k := by
  have hlog : PolyBound (fun k => 786434*k+5) :=
    ((PolyBound.const 786434).mul PolyBound.linear).add (PolyBound.const 5)
  have htime : PolyBound (fun k => (32*K)*(786434*k+5)^c) :=
    (PolyBound.const _).mul (hlog.pow c)
  have hwidth : PolyBound (fun k => B*(786434*k+5)+1) :=
    ((PolyBound.const B).mul hlog).add (PolyBound.const 1)
  obtain ⟨a,ha⟩ := htime.eventually_le_two_pow
  obtain ⟨b,hb⟩ := hwidth.eventually_le_two_pow
  refine ⟨max 12 (max a b),?_⟩
  intro k hk
  refine ⟨by omega,?_,?_⟩
  · intro D hD
    apply time_fit k K c D hD
    rw [log_n]
    exact ha k (by omega)
  · rw [log_n]
    exact hb k (by omega)

variable {Θ I J R X Z : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z]
  (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)
  (ν : R → ℝ) (hν : IsLaw ν)
include hν

/-- Width suffices for the raw conditional information bound with any legal
local kernels; in particular it does not assume independent raw inputs
after conditioning on a transcript. -/
theorem budget_width {Y : Type} [Fintype Y] {w : Nat}
    (p : R → X → Z → Y) (hw : Fits Y w) :
    D.budget κ ν p ≤ (w : ℝ) := by
  unfold InputFamily.budget
  exact condInfoBits_le_width _ _ _
    (D.context_law hν).nonneg (D.context_law hν).mass
    (fun t => (D.raw_law false t.1).nonneg) (fun t => (D.raw_law false t.1).mass)
    (fun t u => (κ.run_law p t.2 u).nonneg) (fun t u => (κ.run_law p t.2 u).mass) hw

theorem block_budget (k W : Nat) (hk : 12 ≤ k) (hw : W+1 ≤ r k)
    (π : Rounds R X Z Unit Unit (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W))
    (i : Nat) (hi : i ≤ r k) :
    D.budget κ ν (π.trace i) ≤ rootInfo k i := by
  have hb := budget_width D κ ν hν (π.trace i) (history_width (L k) (r k) W i)
  by_cases hzero : i = 0
  · subst i
    simpa [rootInfo] using hb
  · have hf := (Nat.mul_le_mul_left (2*width (L k) (r k) W+1) hi).trans
      (padded_records_fit k W hk hw)
    have hf' : (((2*width (L k) (r k) W+1)*i : Nat):ℝ) ≤
        ((N k:Nat):ℝ)*(2:ℝ)^(8192*k) := by exact_mod_cast hf
    exact hb.trans (by simpa [rootInfo,hzero,N,nRoot] using hf')

end
end Reach250.Budget
