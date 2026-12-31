import Reach250.Locality

/-! Prefix comparison for batched CONGEST communication. The previous
blocks' centralized boundary trace is the only history needed. -/
namespace Reach250
open AtlasA

variable {n : Nat} {P : LocalProc} {net : Net n}
  {x y : Fin n → Bits} {w : Option Nat} {c : Coins n}

/-- Equality of all past messages entering the positive-depth region. -/
def BoundaryEq (dep : Fin n → Nat) (t : Nat) : Prop :=
  ∀ u < t, ∀ i, 0 < dep i → ∀ j ∈ net.ports i, dep j = 0 →
    delivered net w j i (localAt P net x w c u j) =
    delivered net w j i (localAt P net y w c u j)

theorem boundaryEq_mono {dep : Fin n → Nat} {t u : Nat} (hu : u ≤ t)
    (h : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep t) :
    BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep u := by
  intro v hv i hi j hj h0
  exact h v (hv.trans_le hu) i hi j hj h0

/-- Previous complete blocks determine the positive-depth replies and all
depth-zero replies in the known side's shrinking region. -/
theorem known_at_blocks (dep col : Fin n → Nat) {L H : Nat} (hL : 0 < L)
    (hdep : ∀ i, ∀ j ∈ net.ports i, dep i ≤ dep j+1)
    (hcol : ∀ i, ∀ j ∈ net.ports i, dep i < L → dep j < L → col j ≤ col i+1)
    (hinit : ∀ i, 0 < dep i ∨ col i < H → x i = y i)
    (b : Nat)
    (htrace : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep (b*L)) :
    ∀ i, 0 < dep i ∨ col i+b*L < H →
      localAt P net x w c (b*L) i = localAt P net y w c (b*L) i := by
  induction b with
  | zero =>
    intro i hi
    simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
    exact localAt_zero_congr (hinit i hi)
  | succ b ih =>
    have htime : (b+1)*L = b*L+L := by rw [Nat.add_mul, Nat.one_mul]
    have hprev := ih (boundaryEq_mono (by rw [htime]; omega) htrace)
    intro i hi
    by_cases h : 0 < dep i
    · have hcentral := central_replay (A := P) (N := net) (x := x) (y := y)
        (w := w) (c := c) (t := 0) dep ((b+1)*L)
        (fun v hv => localAt_zero_congr (hinit v (Or.inl hv)))
        (by simpa only [BoundaryEq, Nat.zero_add] using htrace) i h
      simpa only [Nat.zero_add] using hcentral
    · rw [htime]
      exact block_locality dep col hL le_rfl hdep hcol hprev (by omega) (by rw [htime] at hi; omega)

/-- At any offset up to one block, the known side's depth-zero nodes can
compute their own replies without seeing the opposite side's new messages. -/
theorem known_in_block (dep col : Fin n → Nat) {L H : Nat} (hL : 0 < L)
    (hdep : ∀ i, ∀ j ∈ net.ports i, dep i ≤ dep j+1)
    (hcol : ∀ i, ∀ j ∈ net.ports i, dep i < L → dep j < L → col j ≤ col i+1)
    (hinit : ∀ i, 0 < dep i ∨ col i < H → x i = y i)
    (b d : Nat) (hd : d ≤ L)
    (htrace : BoundaryEq (P := P) (net := net) (x := x) (y := y) (w := w) (c := c) dep (b*L))
    (i : Fin n) (hi : dep i = 0) (hzone : col i+b*L+d < H) :
    localAt P net x w c (b*L+d) i = localAt P net y w c (b*L+d) i :=
  block_locality dep col hL hd hdep hcol
    (known_at_blocks dep col hL hdep hcol hinit b htrace) hi hzone

end Reach250
