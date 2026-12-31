import Reach250.Coins
import Reach250.Decision
import Reach250.Locality

/-! A finite public-coin experiment from the official all-vertices success event.
    Implementing this experiment with a small transcript is a separate step. -/
namespace Reach250
open AtlasA

theorem countBound_mono {n T Q : Nat} {E F : Coins n → Prop} {p p' : ℚ}
    (h : CountBound T Q E p) (hEF : ∀ c, E c → F c) (hp : p' ≤ p) :
    CountBound T Q F p' := by
  let f : {b : Table n T Q // E (extend b)} → {b : Table n T Q // F (extend b)} :=
    fun b => ⟨b.val, hEF _ b.property⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hh := congrArg Subtype.val hab
    exact Subtype.ext hh
  have hc := Nat.card_le_card_of_injective f inj
  unfold CountBound at h ⊢
  refine (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans (h.trans ?_)
  exact_mod_cast hc

/-- All inputs use tables of the same shape. On each fixed input the single
    answer test at time T+d is correct with probability at least 2/3. -/
theorem decision_on_finite_family {ι : Type} [Finite ι] {n T : Nat} (hn : 2 ≤ n)
    (A : LocalProc) (N : Net n) (init : ι → Fin n → Bits) (width : Option Nat)
    (w : ι → Fin n → Fin n → Nat) (s t : Fin n) (target d : Nat)
    (yes : ι → Prop)
    (dist : ∀ x, weightedDist N.g (w x) s t = target ↔ yes x)
    (runs : ∀ x, protocol A N (init x) width T (1-1/(n:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist N.g (w x) s i))) :
    ∃ Q, ∀ x, CountBound T Q
      (fun c => (localAt A N (init x) width c (T+d) t).answer = some (bin target) ↔ yes x)
      ((2:ℚ)/3) := by
  let E := fun x => byRound A N (init x) width T
    (fun y => ∀ i, y i = bin (weightedDist N.g (w x) s i))
  have h : ∀ x, probable T (E x) (1-1/(n:ℚ)^3) := fun x => (runs x).2
  obtain ⟨Q, hQ⟩ := common_public_table h
  refine ⟨Q, fun x => countBound_mono (hQ x) ?_ (success_bound hn)⟩
  intro c hc
  exact (read_decision (t := t) (byRound_pad hc d) target).trans (dist x)

end Reach250
