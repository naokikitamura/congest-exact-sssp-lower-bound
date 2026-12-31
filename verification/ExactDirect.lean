import Direct250
open AtlasA
attribute [local instance] Classical.propDecidable

-- Newly generated independent type expansion: must be checked in fresh environment.
theorem release_target :
    ¬ (∀ b ≥ 1, ∃ (A : LocalProc) (B K c : Nat),
      ∀ (n : Nat) (N : Net n) (id : Fin n → Nat)
        (w : Fin n → Fin n → Nat) (s : Fin n),
        2 ≤ n → simple N.g → connected N.g → idOK id → weightsOK b N.g w →
          protocol A N (weightedInput N id w [b,id s]) (some (B*logSize n))
            (K*(Nat.sqrt n+diameter N.g)*logSize n^c)
            (1-1/(n:ℚ)^3) (fun y => ∀ i, y i=bin (weightedDist N.g w s i))) :=
  solution

#print axioms release_target
