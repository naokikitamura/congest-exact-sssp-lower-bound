import Reach250.RootGadget
import Reach250.BlockProtocol
import Reach250.Transfer

/-! Apply the finite-coin transfer to every raw input pair at the root.
No positive-support property is needed to run the legal fixed network. -/
namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Shared Reach250.Block
noncomputable section

variable (k : Nat) (hk : 12 ≤ k)

def rootInit (a : AliceRaw k) (b : BobRaw k) : Fin (n k) → Bits :=
  weightedInput (rootNet k (by omega)) Gadget.netId
    (rootWeight k (by omega) a b) [1,Gadget.netId (rootSSSPSource k (by omega))]

def rootTime (K c : Nat) : Nat :=
  K*(Nat.sqrt (n k)+diameter (rootNet k (by omega)).g)*logSize (n k)^c

def experiment (P : LocalProc) (W t Q : Nat) :
    Experiment (Table (n k) t Q) (AliceRaw k) (BobRaw k) (nRoot k)
      (L k) (r k) W (Scaling.blocks k) where
  hN := N_pos k
  hr := r_pos k
  hL := rfl
  long := by
    have h := Nat.le_mul_of_pos_left (r k) (N_pos k)
    have hr := r_ge_four k (by omega)
    change 1 < L k
    unfold L
    omega
  large := by
    have hl : r k ≤ L k := Nat.le_mul_of_pos_left _ (N_pos k)
    have h := Nat.le_mul_of_pos_right (L k) (r_pos k)
    have hr := r_ge_four k (by omega)
    omega
  stop := by
    have h := T_blocks k (by omega)
    unfold T H at h
    rw [Nat.mul_comm (Scaling.blocks k) (L k)]
    exact h.symm.le
  layer := rootLayer k (by omega)
  leftGraph := rootLeft k (by omega)
  rightGraph := rootRight k (by omega)
  source := rootSource k (by omega)
  sink := rootSink k (by omega)
  target := rootTarget k
  proc := P
  coins := extend

/-- One table width works for *all* left/right raw pairs. For every positive
support sample, the output bit estimates the label with probability ≥2/3. -/
theorem root_table (P : LocalProc) (W t : Nat) (ht : t ≤ T k)
    (runs : ∀ a b, AtlasA.protocol P (rootNet k (by omega)) (rootInit k hk a b)
      (some W) t (1-1/(n k:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist (rootNet k (by omega)).g
        (rootWeight k (by omega) a b) (rootSSSPSource k (by omega)) i))) :
    ∃ Q, ∀ (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z),
      CountBound t Q
        (fun coins => ((localAt P (rootNet k (by omega)) (rootInit k hk x.val.2.1 x.val.2.2)
          (some W) coins (T k) (rootSSSPSink k (by omega))).answer =
          some (bin (rootTarget k)) ↔ z = true)) ((2:ℚ)/3) := by
  let w := fun x : AliceRaw k × BobRaw k => rootWeight k (by omega) x.1 x.2
  let yes := fun x : AliceRaw k × BobRaw k =>
    weightedDist (rootNet k (by omega)).g (w x) (rootSSSPSource k (by omega))
      (rootSSSPSink k (by omega)) = rootTarget k
  obtain ⟨Q,hQ⟩ := decision_on_finite_family (n_ge_two k) P (rootNet k (by omega))
    (fun x : AliceRaw k × BobRaw k => rootInit k hk x.1 x.2)
    (some W) w (rootSSSPSource k (by omega)) (rootSSSPSink k (by omega))
    (rootTarget k) (T k-t) yes (fun _ => Iff.rfl) (fun x => runs x.1 x.2)
  refine ⟨Q,fun z x => ?_⟩
  have h := hQ x.val.2
  rw [Nat.add_sub_of_le ht] at h
  apply countBound_mono h ?_ le_rfl
  intro coins hc
  exact hc.trans (rootSample_distance k (by omega) z x)

/-- The answer event about the original CONGEST execution is exactly the
Boolean result of the experiment on the extended public random table. -/
theorem experiment_result (P : LocalProc) (W t Q : Nat)
    (seed : Table (n k) t Q) (a : AliceRaw k) (b : BobRaw k) :
    (experiment k hk P W t Q).result seed a b = true ↔
      (localAt P (rootNet k (by omega)) (rootInit k hk a b)
        (some W) (extend seed) (T k) (rootSSSPSink k (by omega))).answer =
      some (bin (rootTarget k)) := by
  unfold Experiment.result
  simp only [decide_eq_true_eq]
  have hh : Scaling.blocks k*L k = T k := by rw [Nat.mul_comm,T_blocks k (by omega)]
  -- Only the final time changes; all data of the experiment are fixed.
  change (localAt P (rootNet k (by omega)) (rootInit k hk a b) (some W)
    (extend seed) (Scaling.blocks k*L k) (rootSSSPSink k (by omega))).answer =
      some (bin (rootTarget k)) ↔ _
  rw [hh]

end
end Reach250.Root
