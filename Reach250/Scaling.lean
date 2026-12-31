import Reach250.GadgetResult
import Mathlib.Data.Nat.Sqrt

/-! Generic polynomial absorption extracted from the verified #285 Budget
module, plus the distinct #250 numerical budget. No streaming reduction. -/
namespace Reach250.Scaling
open AtlasA Gadget

theorem logSize_two_pow {m : Nat} (hm : 0 < m) : logSize (2^m) = m + 1 := by
  have h : 1 < (2 : Nat)^m := Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) hm
  unfold logSize
  apply congrArg Nat.succ
  apply (Nat.log2_eq_iff (Nat.succ_ne_zero _)).mpr
  rw [pow_succ]
  omega

/-- A dyadic interval estimate used to absorb a polynomial into 2^k. -/
theorem square_le_two_pow (j : Nat) (hj : 6 ≤ j) : (j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    have h : (j+1+1)^2 ≤ (j+1)^2 * 2 := by nlinarith
    exact h.trans (Nat.mul_le_mul_right 2 ih)

/-- Explicit (deliberately coarse) threshold for an arbitrary monomial. -/
theorem monomial_le_two_pow (A d k : Nat) (hk : 2^(A+d+6) ≤ k) : A*k^d ≤ 2^k := by
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide)) hk).ne'
  have hj : A+d+6 ≤ k.log2 := (Nat.le_log2 hk0).mpr hk
  have hpow : 2^k.log2 ≤ k := (Nat.le_log2 hk0).mp le_rfl
  have he : A + (k.log2+1)*d ≤ k := by
    calc
      _ ≤ (k.log2+1)*A + (k.log2+1)*d :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = (k.log2+1)*(A+d) := (Nat.mul_add ..).symm
      _ ≤ (k.log2+1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^k.log2 := square_le_two_pow _ (by omega)
      _ ≤ k := hpow
  calc
    A*k^d ≤ 2^A * (2^(k.log2+1))^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_log2_self.le d)
    _ = 2^(A+(k.log2+1)*d) := by rw [Nat.pow_add 2 A, Nat.pow_mul 2 _ d]
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) he

/-- Closure under the operations used in the budget, without having to
expand the coefficients of the resulting polynomial. -/
def PolyBound (f : Nat → Nat) : Prop := ∃ A d : Nat, ∀ k ≥ 1, f k ≤ A*k^d

namespace PolyBound
variable {f g : Nat → Nat}

theorem const (c : Nat) : PolyBound (fun _ => c) :=
  ⟨c, 0, by intro k _; simp⟩

theorem linear : PolyBound (fun k => k) :=
  ⟨1, 1, by intro k _; simp⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k + g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A+B,d+e,?_⟩
  intro k hk
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))
    ((hb k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k * g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A*B,d+e,?_⟩
  intro k hk
  rw [pow_add, mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (ha k hk) (hb k hk)

theorem pow (hf : PolyBound f) (e : Nat) : PolyBound (fun k => f k ^ e) := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨A^e,d*e,?_⟩
  intro k hk
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (ha k hk) _

theorem eventually_le_two_pow (hf : PolyBound f) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, f k ≤ 2^k := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨2^(A+d+6), ?_⟩
  intro k hk
  exact (ha k (le_trans (Nat.pow_pos (by decide)) hk)).trans (monomial_le_two_pow A d k hk)

end PolyBound


def r (k : Nat) := 2^k
def N (k : Nat) := 2^(393216*k)
def L (k : Nat) := N k*r k
def H (k : Nat) := L k*r k
def n (k : Nat) := size (L k)
def T (k : Nat) := H k/4
def blocks (k : Nat) := r k/4

theorem r_pos (k : Nat) : 1 ≤ r k := Nat.pow_pos (by decide)
theorem N_pos (k : Nat) : 1 ≤ N k := Nat.pow_pos (by decide)

theorem L_pow (k : Nat) : L k = 2^(393217*k) := by
  unfold L N r
  rw [← pow_add]
  congr 1 <;> omega

theorem n_pow (k : Nat) : n k = 2^(4+786434*k) := by
  unfold n size
  rw [L_pow,← pow_mul,show (16:Nat)=2^4 by decide,← pow_add]
  congr 1 <;> omega

theorem log_n (k : Nat) : logSize (n k) = 786434*k+5 := by
  rw [n_pow,logSize_two_pow (by omega)]
  omega

theorem sqrt_n (k : Nat) : Nat.sqrt (n k) = 4*L k := by
  unfold n size
  rw [show 16*L k^2 = (4*L k)^2 by ring, Nat.sqrt_eq']

theorem r_ge_four (k : Nat) (hk : 2 ≤ k) : 4 ≤ r k :=
  Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hk

theorem four_dvd_r (k : Nat) (hk : 2 ≤ k) : 4 ∣ r k := by
  refine ⟨2^(k-2),?_⟩
  unfold r
  calc
    (2:Nat)^k = 2^(2+(k-2)) := by congr 1 <;> omega
    _ = 4*2^(k-2) := by rw [pow_add]; rfl

theorem T_blocks (k : Nat) (hk : 2 ≤ k) : T k = L k*blocks k := by
  unfold T H blocks
  exact Nat.mul_div_assoc _ (four_dvd_r k hk)

theorem n_ge_two (k : Nat) : 2 ≤ n k := by
  exact size_ge_two (N_pos k) (r_pos k) rfl

theorem block_count (k : Nat) (hk : 2 ≤ k) : blocks k+1 ≤ r k := by
  have h := r_ge_four k hk
  unfold blocks
  omega

theorem time_fit (k K c D : Nat) (hd : D ≤ 4*L k)
    (h : 32*K*logSize (n k)^c ≤ r k) :
    K*(Nat.sqrt (n k)+D)*logSize (n k)^c ≤ T k := by
  rw [sqrt_n]
  have hm : 4*L k+D ≤ 8*L k := by omega
  have hb : K*(4*L k+D)*logSize (n k)^c ≤ K*(8*L k)*logSize (n k)^c :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  unfold T H
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  calc
    _ ≤ (K*(8*L k)*logSize (n k)^c)*4 := Nat.mul_le_mul_right _ hb
    _ = L k*(32*K*logSize (n k)^c) := by ring
    _ ≤ L k*r k := Nat.mul_le_mul_left _ h

theorem records_fit (k W : Nat) (hk : 2 ≤ k) (hw : W+1 ≤ r k) :
    (r k+1)*T k*(W+1)+1 ≤ N k*2^(8192*k) := by
  have hr := r_ge_four k hk
  have hT : T k ≤ N k*(r k)^2 := by
    unfold T H L
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.div_le_self _ _
  have hr' : r k+1 ≤ 2*r k := by omega
  have hp : 1 ≤ N k*(r k)^4 := Nat.mul_pos (N_pos k) (Nat.pow_pos (r_pos k))
  calc
    _ ≤ (2*r k)*(N k*(r k)^2)*r k+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hr' hT) hw) _
    _ = 2*(N k*(r k)^4)+1 := by ring
    _ ≤ 3*(N k*(r k)^4) := by omega
    _ ≤ (r k)*(N k*(r k)^4) := Nat.mul_le_mul_right _ (by omega)
    _ = N k*(r k)^5 := by ring
    _ ≤ N k*(r k)^8192 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (r_pos k) (by decide))
    _ = _ := by unfold r; rw [← pow_mul, Nat.mul_comm k 8192]

theorem eventual_budget (B K c : Nat) :
    ∃ k₀, ∀ k ≥ k₀, 12 ≤ k ∧ blocks k+1 ≤ r k ∧
      (∀ D ≤ 4*L k, K*(Nat.sqrt (n k)+D)*logSize (n k)^c ≤ T k) ∧
      (r k+1)*T k*(B*logSize (n k)+1)+1 ≤ N k*2^(8192*k) := by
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
  refine ⟨by omega,block_count k (by omega),?_,?_⟩
  · intro D hD
    apply time_fit k K c D hD
    rw [log_n]
    exact ha k (by omega)
  · apply records_fit k _ (by omega)
    rw [log_n]
    exact hb k (by omega)

end Reach250.Scaling
