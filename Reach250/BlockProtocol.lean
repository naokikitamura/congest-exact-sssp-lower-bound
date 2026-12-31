import Reach250.FixedTranscript
import Reach250.Ownership

/-! A single finite experiment. All raw pairs, not just the two supports, are
valid inputs to this simulation. Padding both ownership sets to r+1 slots
makes the common message alphabets explicit; the larger bound is checked
separately. -/
namespace Reach250.Block
open AtlasA Reach285 Reach250.Gadget Reach250.Fixed
noncomputable section

abbrev Payload (L r W : Nat) := Fin L → Fin (r+1) → Fixed.Word W
abbrev LeftMsg (L r W : Nat) := Payload L r W × Bool
abbrev RightMsg (L r W : Nat) := Payload L r W

structure Experiment (R X Z : Type) (N L r W m : Nat) where
  hN : 1 ≤ N
  hr : 1 ≤ r
  hL : L = N*r
  long : 1 < L
  large : 4 ≤ L*r
  stop : m*L ≤ L*r/4
  layer : Fin N → Fin N
  leftGraph : X → Graph N
  rightGraph : Z → Graph N
  source : Fin N
  sink : Fin N
  target : Nat
  proc : LocalProc
  coins : R → Coins (size L)

namespace Experiment
variable {R X Z : Type} {N L r W m : Nat} (E : Experiment R X Z N L r W m)

def msg (seed : R) (x : X) (z : Z) (u : Nat) (j : Fin (r+1)) : Bits :=
  Gadget.trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z) E.source
    E.proc (some W) (E.coins seed) E.long u j

theorem msg_length (seed : R) (x : X) (z : Z) (u : Nat) (j : Fin (r+1)) :
    (E.msg seed x z u j).length ≤ W :=
  delivered_length _ _ _ _ _

def result (seed : R) (x : X) (z : Z) : Bool :=
  decide ((localAt E.proc (net E.hN E.hr E.hL E.layer)
    (init E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z) E.source)
    (some W) (E.coins seed) (m*L) (dst E.hN E.hr E.hL E.sink)).answer = some (bin E.target))

def leftIdeal (i : Nat) (seed : R) (x : X) (z : Z) : LeftMsg L r W :=
  (fun d j => if i < m ∧ j.val*L ≤ L*r/2 then encode W (E.msg seed x z (i*L+d.val) j)
    else fun _ => false,
   if i = m then E.result seed x z else false)

def rightIdeal (i : Nat) (seed : R) (x : X) (z : Z) : RightMsg L r W :=
  fun d j => if i < m ∧ L*r/2 < j.val*L then encode W (E.msg seed x z (i*L+d.val) j)
    else fun _ => false

include E in
theorem time_in_block {i : Nat} (hi : i < m) (d : Fin L) : i*L+d.val ≤ L*r/4 := by
  have h := Nat.mul_le_mul_right L (show i+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at h
  have hs := E.stop
  omega

/-- Equality of all earlier ideal packets implies equality of every
actual capped boundary message before the current block. -/
theorem past_of_history {i : Nat} {seed : R} {x x' : X} {z z' : Z} (hi : i ≤ m)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x' z') :
    ∀ u < i*L, ∀ j, E.msg seed x z u j = E.msg seed x' z' u j := by
  intro u hu j
  have hp : 0 < L := by have h := E.long; omega
  let q : Fin i := ⟨u/L, (Nat.div_lt_iff_lt_mul hp).mpr hu⟩
  let d : Fin L := ⟨u%L,Nat.mod_lt _ hp⟩
  have htime : q.val*L+d.val = u := by
    dsimp [q,d]
    rw [Nat.mul_comm (u/L) L,Nat.add_comm]
    exact Nat.mod_add_div u L
  have hqm : q.val < m := q.isLt.trans_le hi
  obtain ⟨ha,hb⟩ := ideal_old E.leftIdeal E.rightIdeal hh q
  by_cases ho : j.val*L ≤ L*r/2
  · have he := congrFun (congrFun (congrArg Prod.fst ha) d) j
    simp only [leftIdeal,if_pos (And.intro hqm ho)] at he
    rw [htime] at he
    exact encode_inj (E.msg_length ..) (E.msg_length ..) he
  · have he := congrFun (congrFun hb d) j
    have ho' : L*r/2 < j.val*L := by omega
    simp only [rightIdeal,if_pos (And.intro hqm ho')] at he
    rw [htime] at he
    exact encode_inj (E.msg_length ..) (E.msg_length ..) he

theorem left_unique (i : Nat) (seed : R) (x : X) (z z' : Z)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x z') :
    E.leftIdeal i seed x z = E.leftIdeal i seed x z' := by
  apply Prod.ext
  · funext d j
    by_cases h : i < m ∧ j.val*L ≤ L*r/2
    · simp only [leftIdeal,if_pos h]
      apply congrArg (encode W)
      exact owned_left_trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
        E.source E.proc (some W) (E.coins seed) (E.rightGraph z') E.long i d.val
        (Nat.le_of_lt d.isLt) E.large (E.time_in_block h.1 d) j h.2
        (E.past_of_history (Nat.le_of_lt h.1) hh)
    · simp [leftIdeal,h]
  · by_cases he : i = m
    · subst i
      simp only [leftIdeal,if_pos rfl,result]
      have hstop : m*L < L*r := by have h := E.stop; have h' := E.large; omega
      rw [sink_selected E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
        E.source E.proc (some W) (E.coins seed) (E.rightGraph z') E.long m hstop
        (E.past_of_history le_rfl hh) E.sink]
    · simp [leftIdeal,he]

theorem right_unique (i : Nat) (seed : R) (x x' : X) (z : Z)
    (hh : ideal E.leftIdeal E.rightIdeal i seed x z = ideal E.leftIdeal E.rightIdeal i seed x' z) :
    E.rightIdeal i seed x z = E.rightIdeal i seed x' z := by
  funext d j
  by_cases h : i < m ∧ L*r/2 < j.val*L
  · simp only [rightIdeal,if_pos h]
    apply congrArg (encode W)
    exact owned_right_trace E.hN E.hr E.hL E.layer (E.leftGraph x) (E.rightGraph z)
      E.source E.proc (some W) (E.coins seed) (E.leftGraph x') E.long i d.val
      (Nat.le_of_lt d.isLt) E.large (E.time_in_block h.1 d) j h.2
      (E.past_of_history (Nat.le_of_lt h.1) hh)
  · simp [rightIdeal,h]

def play : Rounds R X Z Unit Unit (LeftMsg L r W) (RightMsg L r W) :=
  Fixed.protocol E.leftIdeal E.rightIdeal

theorem play_trace (i : Nat) (seed : R) (x : X) (z : Z) :
    E.play.trace i seed x z = ideal E.leftIdeal E.rightIdeal i seed x z :=
  protocol_trace _ _ E.left_unique E.right_unique i seed x z

def answer {i : Nat} (hm : m < i) (p : Hist (LeftMsg L r W) (RightMsg L r W) i) : Bool :=
  (p.2 ⟨m,hm⟩).2.1.2

theorem answer_play {i : Nat} (hm : m < i) (seed : R) (x : X) (z : Z) :
    answer hm (E.play.trace i seed x z) = E.result seed x z := by
  rw [E.play_trace]
  simp [answer,ideal,leftIdeal]

end Experiment

def width (L r W : Nat) : Nat := (W+1)*(r+1)*L

theorem payload_width (L r W : Nat) : Fits (Payload L r W) (width L r W) :=
  ((word_width W).array (r+1)).array L

/-- Uniform upper bound including unused slots, one answer bit in every
round, and all subsequent padding rounds. -/
theorem history_width (L r W i : Nat) :
    Fits (Hist (LeftMsg L r W) (RightMsg L r W) i) ((2*width L r W+1)*i) := by
  have hu : Fits Unit 0 := by simp [Fits]
  have hb : Fits Bool 1 := by simp [Fits]
  have ha : Fits (LeftMsg L r W) (width L r W+1) := (payload_width ..).pair hb
  classical
  have hc : Fits (Unit × LeftMsg L r W × RightMsg L r W) (0+((width L r W+1)+width L r W)) :=
    hu.pair (ha.pair (payload_width L r W))
  have hh : Fits (Fin i → Unit × LeftMsg L r W × RightMsg L r W) ((0+((width L r W+1)+width L r W))*i) :=
    hc.array i
  have hf := hu.pair hh
  convert hf using 1 <;> ring

end
end Reach250.Block
