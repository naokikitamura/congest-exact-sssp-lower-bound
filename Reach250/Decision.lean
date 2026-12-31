import Definitions.Def_TCS500_A_Network

/-! Specialize the exact problem to b = 1 and read a decision from an answer. -/
namespace Reach250
open AtlasA

/-- TCS-6555 at a single value of its weight exponent. -/
def AtLinearWeights : Prop :=
  ∃ (A : LocalProc) (B K c : Nat), ∀ (n : Nat) (N : Net n) (id : Fin n → Nat)
    (w : Fin n → Fin n → Nat) (s : Fin n), 2 ≤ n → simple N.g → connected N.g →
    idOK id → weightsOK 1 N.g w →
    protocol A N (weightedInput N id w [1,id s]) (some (B*logSize n))
      (K*(Nat.sqrt n + diameter N.g)*logSize n^c)
      (1-1/(n:ℚ)^3) (fun y => ∀ i, y i = bin (weightedDist N.g w s i))

theorem sufficient_b_one (h : ¬ AtLinearWeights) : ¬ TCS6555 :=
  fun hpos => h (hpos 1 (Nat.le_refl 1))

theorem id_succ_ok (n : Nat) : idOK (fun i : Fin n => i.val + 1) := by
  constructor
  · intro i j hij
    apply Fin.ext
    exact Nat.succ.inj hij
  · intro i
    have lim : n ≤ n^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt i.isLt)
    exact ⟨Nat.succ_pos _, Nat.le_trans i.isLt lim⟩

theorem success_bound {n : Nat} (hn : 2 ≤ n) : (2:ℚ)/3 ≤ 1-1/(n:ℚ)^3 := by
  have h2 : (2:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have h8 : (8:ℚ) ≤ (n:ℚ)^3 := by
    have := pow_le_pow_left₀ (show (0:ℚ) ≤ 2 by decide) h2 3
    exact this
  have hu := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by decide)
    (show (0:ℚ) < 8 by decide) h8
  linarith

theorem bin_injective : Function.Injective AtlasA.bin := by
  intro a b hab
  have len := congrArg List.length hab
  simp [AtlasA.bin] at len
  unfold AtlasA.bin at hab
  rw [← len] at hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < a.log2+1
  · exact List.map_inj_left.mp hab i (by simpa using h)
  · have ha : a < 2^i := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b < 2^i := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]

/-- Correctness of all outputs implies the one equality test needed at t. -/
theorem read_decision {n : Nat} {A : LocalProc} {N : Net n} {x : Fin n → Bits}
    {W : Option Nat} {c : Coins n} {T : Nat} {s t : Fin n} {w : Fin n → Fin n → Nat}
    (good : byRound A N x W T (fun y => ∀ i, y i = bin (weightedDist N.g w s i)) c)
    (target : Nat) :
    ((localAt A N x W c T t).answer = some (bin target) ↔ weightedDist N.g w s t = target) := by
  obtain ⟨y, hy, correct⟩ := good
  rw [hy t, correct t, Option.some.injEq]
  exact bin_injective.eq_iff

end Reach250
