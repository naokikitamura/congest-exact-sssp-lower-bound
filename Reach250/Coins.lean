import Definitions.Def_TCS500_A_Network

/-! A finite input family can use a single width for its public random tape.
    Only success events, not full replies, are assumed to have finite support. -/
namespace Reach250
open AtlasA

abbrev Table (n T q : Nat) := Fin (T+1) → Fin n → Fin q → Bool

variable {n T q r : Nat}

def extend (b : Table n T q) : Coins n :=
  fun t i j => if h : t<T+1 ∧ j<q then b ⟨t,h.1⟩ i ⟨j,h.2⟩ else false

def cut (T q : Nat) (c : Coins n) : Table n T q := fun t i j => c t.val i j.val

def splitTable (n T q r : Nat) : Table n T (q+r) ≃ Table n T q × Table n T r where
  toFun b := (fun t i j => b t i (Fin.castAdd r j), fun t i j => b t i (Fin.natAdd q j))
  invFun bc := fun t i => Fin.append (bc.1 t i) (bc.2 t i)
  left_inv b := by
    funext t i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      exact Fin.append_left _ _ k
    · intro k
      exact Fin.append_right _ _ k
  right_inv bc := by
    apply Prod.ext
    · funext t i j
      exact Fin.append_left _ _ j
    · funext t i j
      exact Fin.append_right _ _ j

theorem cut_extend (b : Table n T (q+r)) :
    cut T q (extend b) = (splitTable n T q r b).1 := by
  funext t i j
  unfold cut extend
  rw [dif_pos ⟨t.isLt, by omega⟩]
  rfl

def CountBound (T q : Nat) (E : Coins n → Prop) (p : ℚ) : Prop :=
  p * (Nat.card (Table n T q) : ℚ) ≤
    (Nat.card {b : Table n T q // E (extend b)} : ℚ)

theorem countBound_add {E : Coins n → Prop} {p : ℚ}
    (stable : ∀ c, E c ↔ E (extend (cut T q c)))
    (bound : CountBound T q E p) (r : Nat) : CountBound T (q+r) E p := by
  let parts := splitTable n T q r
  have he (b : Table n T (q+r)) : E (extend b) ↔ E (extend (parts b).1) := by
    rw [stable (extend b), cut_extend]
  let good : {b : Table n T (q+r) // E (extend b)} ≃
      {a : Table n T q // E (extend a)} × Table n T r :=
    { toFun := fun b => (⟨(parts b.val).1, (he b.val).mp b.property⟩, (parts b.val).2)
      invFun := fun a => ⟨parts.symm (a.1.val, a.2), (he _).mpr (by
        rw [parts.apply_symm_apply]
        exact a.1.property)⟩
      left_inv := by
        intro b
        apply Subtype.ext
        exact parts.symm_apply_apply b.val
      right_inv := by
        rintro ⟨⟨a, ha⟩, b⟩
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (parts.apply_symm_apply (a,b))
        · have hh := congrArg Prod.snd (parts.apply_symm_apply (a,b))
          exact hh }
  unfold CountBound at bound ⊢
  rw [Nat.card_congr parts, Nat.card_congr good, Nat.card_prod, Nat.card_prod,
      Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)

theorem probable_eventually {E : Coins n → Prop} {p : ℚ} (h : probable T E p) :
    ∃ q, ∀ Q ≥ q, CountBound T Q E p := by
  obtain ⟨q, stable, bound⟩ := h
  refine ⟨q, ?_⟩
  intro Q hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact countBound_add stable bound r

/-- All inputs use exactly the same uniform table, even when the witnesses to
    probable have different widths. Nothing asserts that all inputs succeed together. -/
theorem common_public_table {ι : Type} [Finite ι] {E : ι → Coins n → Prop}
    {p : ℚ} (h : ∀ i, probable T (E i) p) :
    ∃ Q, ∀ i, CountBound T Q (E i) p := by
  classical
  choose q hq using fun i => probable_eventually (h i)
  obtain ⟨Q, hQ⟩ := (Set.finite_range q).bddAbove
  exact ⟨Q, fun i => hq i Q (hQ (Set.mem_range_self i))⟩

end Reach250
