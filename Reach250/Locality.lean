import Definitions.Def_TCS500_A_Network

/-! Congruence and boundary lemmas for the TCS-6555 local semantics.
    Two runs use the same public topology, port order and table of random bits.
    The region and its boundary are parameters, not a particular graph gadget. -/
namespace Reach250
open AtlasA

variable {n : Nat} {A : LocalProc} {N : Net n} {x y : Fin n → Bits}
  {w : Option Nat} {c : Coins n} {t : Nat} {i : Fin n}

/-- On a fixed topology only incident weights enter a vertex's initial input. -/
theorem weightedInput_congr (id : Fin n → Nat) (params : List Nat)
    {u v : Fin n → Fin n → Nat} (h : ∀ j ∈ N.ports i, u i j = v i j) :
    weightedInput N id u params i = weightedInput N id v params i := by
  unfold weightedInput
  have he : (N.ports i).flatMap (fun j => [id j, u i j]) =
      (N.ports i).flatMap (fun j => [id j, v i j]) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    rw [h j hj]
  rw [he]

theorem localAt_zero_congr (h : x i = y i) :
    localAt A N x w c 0 i = localAt A N y w c 0 i := by
  simp only [localAt, h]

/-- The bits delivered from sender j to receiver i, before the next local update.
    A missing list entry contributes the empty string. -/
def delivered (N : Net n) (w : Option Nat) (j i : Fin n) (r : NodeReply) : Bits :=
  capMessage w (r.send.getD ((N.ports j).idxOf i) [])

theorem delivered_length (N : Net n) (b : Nat) (j i : Fin n) (r : NodeReply) :
    (delivered N (some b) j i r).length ≤ b := by
  simp [delivered, capMessage]

theorem localAt_succ_congr
    (self : localAt A N x w c t i = localAt A N y w c t i)
    (incoming : ∀ j ∈ N.ports i,
      delivered N w j i (localAt A N x w c t j) =
        delivered N w j i (localAt A N y w c t j)) :
    localAt A N x w c (t+1) i = localAt A N y w c (t+1) i := by
  have he : (N.ports i).map (fun j => delivered N w j i (localAt A N x w c t j)) =
      (N.ports i).map (fun j => delivered N w j i (localAt A N y w c t j)) :=
    List.map_congr_left incoming
  unfold delivered at he
  simp only [localAt, self, he]

/-- Once the previous answer is present the next reply has no outgoing messages.
    No such emptiness is assumed for the first reply carrying the answer. -/
theorem localAt_after_answer {z : Bits}
    (h : (localAt A N x w c t i).answer = some z) :
    localAt A N x w c (t+1) i = ⟨[], [], some z⟩ := by
  simp only [localAt, h]

theorem answer_stable {z : Bits}
    (h : (localAt A N x w c t i).answer = some z) (d : Nat) :
    (localAt A N x w c (t+d) i).answer = some z := by
  induction d with
  | zero => exact h
  | succ d ih => rw [Nat.add_succ, localAt_after_answer ih]

theorem byRound_pad {ok : (Fin n → Bits) → Prop}
    (h : byRound A N x w t ok c) (d : Nat) :
    byRound A N x w (t+d) ok c := by
  obtain ⟨a, ha, hok⟩ := h
  exact ⟨a, fun j => answer_stable (ha j) d, hok⟩

/-- Knowledge propagates on a shrinking region. For a fixed central region,
    agreement of capped messages from its boundary suffices throughout a block. -/
theorem region_congr (R : Nat → Fin n → Prop) (d : Nat)
    (start : ∀ i, R 0 i → localAt A N x w c t i = localAt A N y w c t i)
    (shrink : ∀ u < d, ∀ i, R (u+1) i → R u i)
    (boundary : ∀ u < d, ∀ i, R (u+1) i → ∀ j ∈ N.ports i, ¬ R u j →
      delivered N w j i (localAt A N x w c (t+u) j) =
        delivered N w j i (localAt A N y w c (t+u) j)) :
    ∀ i, R d i → localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  induction d with
  | zero => exact start
  | succ d ih =>
    have prev := ih (fun u hu => shrink u (Nat.lt_succ_of_lt hu))
      (fun u hu => boundary u (Nat.lt_succ_of_lt hu))
    intro i hi
    rw [Nat.add_succ]
    apply localAt_succ_congr (prev i (shrink d (Nat.lt_succ_self d) i hi))
    intro j hj
    by_cases h : R d j
    · rw [prev j h]
    · exact boundary d (Nat.lt_succ_self d) i hi j hj h

/-- A block of at most L rounds, viewed from either end of the network.
    Give columns and their hubs depth 0, the interior of each spoke its distance
    to the corresponding hub and the center (and all extra branches) depth L.
    For depth < L, col is the column of attachment measured from the chosen end.
    At depth L no condition is imposed on this column label. -/
theorem block_locality (dep col : Fin n → Nat) {L H d : Nat}
    (hL : 0 < L) (hd : d ≤ L)
    (hdep : ∀ i, ∀ j ∈ N.ports i, dep i ≤ dep j + 1)
    (hcol : ∀ i, ∀ j ∈ N.ports i, dep i < L → dep j < L → col j ≤ col i + 1)
    (initial : ∀ i, 0 < dep i ∨ col i + t < H →
      localAt A N x w c t i = localAt A N y w c t i)
    (hi : dep i = 0) (hzone : col i + t + d < H) :
    localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  let R := fun u j => u < dep j ∨ (dep j < L ∧ col j + t + u < H)
  refine region_congr R d ?_ ?_ ?_ i (Or.inr ⟨by omega, hzone⟩)
  · intro j hj
    apply initial j
    unfold R at hj
    omega
  · intro u hu j hj
    unfold R at hj ⊢
    omega
  · intro u hu j hj k hk outside
    exfalso
    unfold R at hj outside
    have hstep := hdep j k hk
    have hstep' := hcol j k hk
    have hklt : dep k < L := by omega
    by_cases hjlt : dep j < L
    · have := hstep' hjlt hklt
      omega
    · omega

/-- For central replay only the capped trace from depth zero into positive
    depth is needed. Internal communication need not be recorded. -/
theorem central_replay (dep : Fin n → Nat) (d : Nat)
    (initial : ∀ i, 0 < dep i →
      localAt A N x w c t i = localAt A N y w c t i)
    (trace : ∀ u < d, ∀ i, 0 < dep i → ∀ j ∈ N.ports i, dep j = 0 →
      delivered N w j i (localAt A N x w c (t+u) j) =
        delivered N w j i (localAt A N y w c (t+u) j)) :
    ∀ i, 0 < dep i → localAt A N x w c (t+d) i = localAt A N y w c (t+d) i := by
  apply region_congr (fun _ j => 0 < dep j) d initial (fun _ _ _ h => h)
  intro u hu j hj k hk outside
  exact trace u hu j hj k hk (Nat.eq_zero_of_not_pos outside)

end Reach250
