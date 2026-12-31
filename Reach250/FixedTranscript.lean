import Reach285.MultiRound
import Reach285.FiniteWidth
import Reach250.Locality

/-! A fixed alphabet for capped messages, and a two-party protocol constructed
from a proposed ideal transcript using only each party's input and the prefix. -/
namespace Reach250.Fixed
open AtlasA Reach285
open scoped Classical
noncomputable section

abbrev Word (W : Nat) := Fin (W+1) → Bool

def encode (W : Nat) (xs : Bits) : Word W :=
  fun j => if h : j.val < xs.length then xs[j.val] else decide (j.val = xs.length)

theorem encode_inj {W : Nat} {xs ys : Bits} (hx : xs.length ≤ W) (hy : ys.length ≤ W)
    (h : encode W xs = encode W ys) : xs = ys := by
  have hl : xs.length = ys.length := by
    rcases lt_trichotomy xs.length ys.length with hlt|he|hgt
    · have hh := congrFun h (⟨ys.length, by omega⟩ : Fin (W+1))
      simp [encode, show ¬ys.length < xs.length by omega, show ys.length ≠ xs.length by omega] at hh
    · exact he
    · have hh := congrFun h (⟨xs.length, by omega⟩ : Fin (W+1))
      simp [encode, show ¬xs.length < ys.length by omega, show xs.length ≠ ys.length by omega] at hh
  apply List.ext_getElem hl
  intro i hi hj
  have hh := congrFun h (⟨i,by omega⟩ : Fin (W+1))
  simpa only [encode, dif_pos hi, dif_pos hj] using hh

theorem word_width (W : Nat) : Fits (Word W) (W+1) := by
  unfold Fits Word
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

variable {R X Z A B : Type}
abbrev Hist (A B : Type) (i : Nat) := History Unit Unit A B i

def ideal (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)
    (i : Nat) (r : R) (x : X) (z : Z) : Hist A B i :=
  ((),fun j => ((),a j.val r x z,b j.val r x z))

theorem ideal_old (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)
    {i : Nat} {r : R} {x x' : X} {z z' : Z}
    (h : ideal a b i r x z = ideal a b i r x' z') (j : Fin i) :
    a j.val r x z = a j.val r x' z' ∧ b j.val r x z = b j.val r x' z' := by
  have hj := congrArg (fun t : Hist A B i => (t.2 j).2) h
  exact ⟨congrArg Prod.fst hj,congrArg Prod.snd hj⟩

variable (a : Nat → R → X → Z → A) (b : Nat → R → X → Z → B)

def left [Inhabited A] (i : Nat) (r : R) (p : Hist A B i) (x : X) : A :=
  if h : ∃ z, ideal a b i r x z = p then a i r x (Classical.choose h) else default

def right [Inhabited B] (i : Nat) (r : R) (p : Hist A B i) (z : Z) : B :=
  if h : ∃ x, ideal a b i r x z = p then b i r (Classical.choose h) z else default

def protocol [Inhabited A] [Inhabited B] : Rounds R X Z Unit Unit A B where
  pre := fun _ _ _ => ()
  short := fun _ _ _ _ _ => ()
  sendA := fun i r p _ x => left a b i r p x
  sendB := fun i r p _ z => right a b i r p z
  pre_rect := fun _ _ _ _ _ _ => rfl
  short_rect := fun _ _ _ _ _ _ _ _ => rfl

/-- The local maps don't receive the other input; choice is over compatible
hypothetical inputs. Unreachable histories get the fixed default. -/
theorem left_ideal [Inhabited A]
    (unique : ∀ i r x z z', ideal a b i r x z = ideal a b i r x z' →
      a i r x z = a i r x z') (i : Nat) (r : R) (x : X) (z : Z) :
    left a b i r (ideal a b i r x z) x = a i r x z := by
  unfold left
  have ex : ∃ z', ideal a b i r x z' = ideal a b i r x z := ⟨z,rfl⟩
  rw [dif_pos ex]
  exact unique i r x _ z (Classical.choose_spec ex)

theorem right_ideal [Inhabited B]
    (unique : ∀ i r x x' z, ideal a b i r x z = ideal a b i r x' z →
      b i r x z = b i r x' z) (i : Nat) (r : R) (x : X) (z : Z) :
    right a b i r (ideal a b i r x z) z = b i r x z := by
  unfold right
  have ex : ∃ x', ideal a b i r x' z = ideal a b i r x z := ⟨x,rfl⟩
  rw [dif_pos ex]
  exact unique i r _ x z (Classical.choose_spec ex)

theorem protocol_trace [Inhabited A] [Inhabited B]
    (ha : ∀ i r x z z', ideal a b i r x z = ideal a b i r x z' →
      a i r x z = a i r x z')
    (hb : ∀ i r x x' z, ideal a b i r x z = ideal a b i r x' z →
      b i r x z = b i r x' z)
    (i : Nat) (r : R) (x : X) (z : Z) :
    (protocol a b).trace i r x z = ideal a b i r x z := by
  induction i with
  | zero =>
    change ((),fun j : Fin 0 => Fin.elim0 j) = ideal a b 0 r x z
    exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  | succ i ih =>
    rw [Rounds.trace,ih]
    change ((), Fin.snoc (α := fun _ : Fin (i+1) => Unit × A × B) (ideal a b i r x z).2
      ((),left a b i r (ideal a b i r x z) x,right a b i r (ideal a b i r x z) z)) = _
    rw [left_ideal a b ha,right_ideal a b hb]
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ideal]
    · simp [ideal]

end
end Reach250.Fixed
