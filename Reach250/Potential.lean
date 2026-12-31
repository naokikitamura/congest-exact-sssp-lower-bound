import Definitions.Def_TCS500_A_Network

/-! The potential argument for TCS-6555 with the official walk and distance.
    All potentials and weights are natural numbers. No priority or positivity
    assumptions on the weights are necessary for these lemmas. -/
namespace Reach250
open AtlasA

variable {n : Nat} {g : Graph n} {w : Fin n → Fin n → Nat}
    {φ : Fin n → Nat} {s t : Fin n} {p : List (Fin n)}

/-- Exactly the summand expression in AtlasA.weightedDist. -/
def walkCost (w : Fin n → Fin n → Nat) (s : Fin n) (p : List (Fin n)) : Nat :=
  (((s :: p).zip p).map fun (a,b) => w a b).sum

theorem walkCost_cons (u : Fin n) :
    walkCost w s (u :: p) = w s u + walkCost w u p := by
  simp [walkCost]

/-- The potential lower bound is attained iff every step is tight. -/
theorem walk_potential (hp : walk g s t p)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    φ t ≤ φ s + walkCost w s p ∧
    (φ t = φ s + walkCost w s p ↔
      (s :: p).IsChain (fun a b => φ b = φ a + w a b)) := by
  induction p generalizing s with
  | nil =>
    have he : s = t := by simpa using hp.1
    subst t
    exact ⟨Nat.le_refl _, ⟨fun _ => .singleton _, fun _ => rfl⟩⟩
  | cons u p ih =>
    obtain ⟨hstep, hchain⟩ := List.isChain_cons_cons.mp hp.2
    have hu : walk g u t p := ⟨by simpa only [List.getLast?_cons_cons] using hp.1, hchain⟩
    obtain ⟨hle, hiff⟩ := ih hu
    have hfirst := hφ s u hstep
    rw [walkCost_cons, List.isChain_cons_cons, ← hiff]
    omega

theorem weightedDist_attained (hg : connected g) (w : Fin n → Fin n → Nat)
    (s t : Fin n) :
    ∃ p, walk g s t p ∧ weightedDist g w s t = walkCost w s p := by
  obtain ⟨p, hp⟩ := hg s t
  let costs := {k : Nat | ∃ q, walk g s t q ∧ k = walkCost w s q}
  have ne : costs.Nonempty := ⟨walkCost w s p, p, hp, rfl⟩
  exact Nat.sInf_mem ne

theorem weightedDist_le_cost (hp : walk g s t p) (w : Fin n → Fin n → Nat) :
    weightedDist g w s t ≤ walkCost w s p := by
  unfold weightedDist
  exact Nat.sInf_le ⟨p, hp, rfl⟩

theorem weightedDist_potential (hg : connected g) (s t : Fin n)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    φ t ≤ φ s + weightedDist g w s t := by
  obtain ⟨p, hp, he⟩ := weightedDist_attained hg w s t
  rw [he]
  exact (walk_potential hp hφ).1

/-- In the gadget, the source has potential zero and the target has
    potential equal to the distance used for the decision. -/
theorem weightedDist_eq_iff_tight (hg : connected g) (hs : φ s = 0)
    (hφ : ∀ a b, g a b = true → φ b ≤ φ a + w a b) :
    weightedDist g w s t = φ t ↔
      ∃ p, walk g s t p ∧ (s :: p).IsChain (fun a b => φ b = φ a + w a b) := by
  constructor
  · intro hd
    obtain ⟨p, hp, he⟩ := weightedDist_attained hg w s t
    exact ⟨p, hp, (walk_potential hp hφ).2.mp (by omega)⟩
  · rintro ⟨p, hp, ht⟩
    have he := (walk_potential hp hφ).2.mpr ht
    have hl := weightedDist_potential hg s t hφ
    have hu := weightedDist_le_cost hp w
    omega

end Reach250
