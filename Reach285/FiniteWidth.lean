import Definitions.Def_TCS500_A_Foundations

/-! Generic finite type widths extracted unchanged from Reach285.Packet. -/
namespace Reach285

/-- A bit budget for a finite type. -/
def Fits (α : Type) [Fintype α] (k : Nat) : Prop := Fintype.card α ≤ 2 ^ k

theorem Fits.pair {α β : Type} [Fintype α] [Fintype β] {j k : Nat}
    (h : Fits α j) (g : Fits β k) : Fits (α × β) (j + k) := by
  unfold Fits
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul h g

theorem Fits.array {α : Type} [Fintype α] {k : Nat} (n : Nat) (h : Fits α k) :
    Fits (Fin n → α) (k * n) := by
  unfold Fits
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left h n

theorem Fits.fin (n : Nat) : Fits (Fin n) (n.log2 + 1) := by
  unfold Fits
  rw [Fintype.card_fin]
  exact Nat.le_of_lt Nat.lt_log2_self

theorem Fits.bits {α : Type} [Fintype α] {k : Nat} (h : Fits α k) :
    Nonempty (α ↪ (Fin k → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact h

end Reach285
