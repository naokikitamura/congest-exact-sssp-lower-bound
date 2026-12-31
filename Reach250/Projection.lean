import Reach250.Potential

/-! Reduce the distance comparison to local projection and routing obligations.
    The projection need not be injective. Both endpoints of a tight step
    can represent the same vertex of the directed input graph. -/
namespace Reach250
open AtlasA

variable {m n : Nat} {g : Graph n} {w : Fin n → Fin n → Nat} {φ : Fin n → Nat}
    {a b c : Fin n} {G : Graph m}

def Tight (g : Graph n) (w : Fin n → Fin n → Nat) (φ : Fin n → Nat)
    (a b : Fin n) : Prop :=
  ∃ p, walk g a b p ∧ (a :: p).IsChain (fun x y => φ y = φ x + w x y)

theorem tight_refl (a : Fin n) : Tight g w φ a a :=
  ⟨[], ⟨rfl, .singleton _⟩, .singleton _⟩

theorem tight_prepend (hab : g a b = true) (he : φ b = φ a + w a b)
    (t : Tight g w φ b c) : Tight g w φ a c := by
  obtain ⟨p, ⟨hend, hp⟩, hφ⟩ := t
  exact ⟨b :: p, ⟨by simpa only [List.getLast?_cons_cons] using hend,
    List.isChain_cons_cons.mpr ⟨hab, hp⟩⟩, List.isChain_cons_cons.mpr ⟨he, hφ⟩⟩

theorem tight_trans (ab : Tight g w φ a b) (bc : Tight g w φ b c) :
    Tight g w φ a c := by
  obtain ⟨p, hp, he⟩ := ab
  induction p generalizing a with
  | nil =>
    have h : a = b := by simpa using hp.1
    exact h.symm ▸ bc
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    obtain ⟨e1, e2⟩ := List.isChain_cons_cons.mp he
    exact tight_prepend h1 e1
      (ih ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ e2)

/-- Project a tight walk, deleting consecutive repetitions. -/
theorem project_tight (π : Fin n → Fin m)
    (step : ∀ x y, g x y = true → φ y = φ x + w x y → π x = π y ∨ G (π x) (π y) = true)
    (t : Tight g w φ a b) : reachable G (π a) (π b) := by
  obtain ⟨p, hp, he⟩ := t
  induction p generalizing a with
  | nil =>
    have h : a = b := by simpa using hp.1
    subst a
    exact ⟨[], rfl, .singleton _⟩
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    obtain ⟨e1, e2⟩ := List.isChain_cons_cons.mp he
    have suf := ih (a := u) ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ e2
    rcases step a u h1 e1 with same | arc
    · rw [same]
      exact suf
    · obtain ⟨q, hq⟩ := suf
      exact ⟨π u :: q, by simpa only [List.getLast?_cons_cons] using hq.1,
        List.isChain_cons_cons.mpr ⟨arc, hq.2⟩⟩

/-- Start at either entrance, move to the side that owns the next arc,
    then follow it. After the last arc move to the designated exit. -/
theorem lift_directed {s t : Fin m} (entry : Fin m → Bool → Fin n)
    (route : ∀ x y, G x y = true → ∀ side, ∃ side',
      Tight g w φ (entry x side) (entry y side'))
    (finish : ∀ side, Tight g w φ (entry t side) b) (hr : reachable G s t) :
    ∀ side, Tight g w φ (entry s side) b := by
  obtain ⟨p, hp⟩ := hr
  induction p generalizing s with
  | nil =>
    have h : s = t := by simpa using hp.1
    rw [h]
    exact finish
  | cons u p ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hp.2
    intro side
    obtain ⟨side', seg⟩ := route s u h1 side
    exact tight_trans seg (ih (s := u)
      ⟨by simpa only [List.getLast?_cons_cons] using hp.1, h2⟩ side')

/-- The remaining hypotheses are precisely graph-specific obligations.
    false designates the left side. -/
theorem dist_iff_reachable {s t : Fin m} (π : Fin n → Fin m)
    (entry : Fin m → Bool → Fin n) (hg : connected g)
    (hs : φ (entry s false) = 0) (src : π (entry s false) = s) (dst : π b = t)
    (bound : ∀ x y, g x y = true → φ y ≤ φ x + w x y)
    (step : ∀ x y, g x y = true → φ y = φ x + w x y → π x = π y ∨ G (π x) (π y) = true)
    (route : ∀ x y, G x y = true → ∀ side, ∃ side',
      Tight g w φ (entry x side) (entry y side'))
    (finish : ∀ side, Tight g w φ (entry t side) b) :
    weightedDist g w (entry s false) b = φ b ↔ reachable G s t := by
  rw [weightedDist_eq_iff_tight hg hs bound]
  constructor
  · intro h
    have res := project_tight (a := entry s false) (b := b) π step h
    rwa [src, dst] at res
  · intro h
    exact lift_directed entry route finish h false

end Reach250
