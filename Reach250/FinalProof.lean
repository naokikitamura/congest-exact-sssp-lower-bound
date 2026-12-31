import Reach250.RootExperiment
import Reach250.ProtocolBudget
import Reach250.UniformBridge

/-! Close the official CONGEST statement using the root's verified Hu
bound, not the streaming reduction. The two compared laws use the
same finite public coin space, and the prefix is the actual protocol trace. -/
namespace Reach250.Root
open AtlasA Reach285 Reach285.RecGraph Reach250.Scaling Reach250.Shared Reach250.Block
open Reach250.UniformBridge Reach250.Budget Reach285.ChildSampling Reach285.OutputGap
noncomputable section

theorem root_contradiction (k : Nat) (hk : 12 ≤ k)
    (P : LocalProc) (W t : Nat) (ht : t ≤ T k) (hw : W+1 ≤ r k)
    (runs : ∀ a b, AtlasA.protocol P (rootNet k (by omega)) (rootInit k hk a b)
      (some W) t (1-1/(n k:ℚ)^3)
      (fun y => ∀ i, y i = bin (weightedDist (rootNet k (by omega)).g
        (rootWeight k (by omega) a b) (rootSSSPSource k (by omega)) i))) : False := by
  obtain ⟨Q,hQ⟩ := root_table k hk P W t ht runs
  let R := Table (n k) t Q
  let E := experiment k hk P W t Q
  let π := E.play
  have hm : Scaling.blocks k < r k := by have h := block_count k (by omega); omega
  let ans : Fixed.Hist (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W) (r k) → Bool :=
    Experiment.answer hm
  let family := D H0_pos (rootTree k) candidates_pos
  let κ := seedKernel R (AliceRaw k) (BobRaw k)
  have hν : IsLaw (uniform R) := uniform_law (Fintype.card_pos (α := R))
  have hb : ∀ i ≤ r k, family.budget κ (uniform R) (π.trace i) ≤ rootInfo k i :=
    block_budget family κ (uniform R) hν k W hk hw π
  have htv := root_Hu_small k hk R (AliceRaw k) (BobRaw k) Unit Unit
    (LeftMsg (L k) (r k) W) (RightMsg (L k) (r k) W)
    (uniform R) κ π hν (by simp) hb
  have hgood (z : Bool) (x : Support H0_pos candidates_pos (rootTree k) z) :
      (7:ℝ)/12 < ((Finset.univ.filter fun seed : R =>
        ans (π.trace (r k) seed x.val.2.1 x.val.2.2) = z).card : ℝ) / Fintype.card R := by
    refine countBound_prob (fun seed : R => ans (π.trace (r k) seed x.val.2.1 x.val.2.2)) z (E := fun coins =>
      (localAt P (rootNet k (by omega)) (rootInit k hk x.val.2.1 x.val.2.2)
        (some W) coins (T k) (rootSSSPSink k (by omega))).answer =
        some (bin (rootTarget k)) ↔ z = true) (hQ z x) ?_
    intro seed
    have he := experiment_result k hk P W t Q seed x.val.2.1 x.val.2.2
    have hout : ans (π.trace (r k) seed x.val.2.1 x.val.2.2) = E.result seed x.val.2.1 x.val.2.2 :=
      E.answer_play hm seed x.val.2.1 x.val.2.2
    rw [hout,← he]
    cases z <;> simp [E]
  have hgap := obs_gap family (π.trace (r k)) ans hgood
  exact (not_lt_of_ge htv) hgap

/-- Arbitrary polynomial-log factors, as in the exact official definitions:
the parameters k, L, H are selected only after the machine and constants. -/
theorem no_linear_weights : ¬ Reach250.AtLinearWeights := by
  rintro ⟨P,B,K,c,alg⟩
  obtain ⟨k,hk⟩ := eventual_parameters B K c
  obtain ⟨hk12,ht,hw⟩ := hk k le_rfl
  let t := rootTime k hk12 K c
  let W := B*logSize (n k)
  have hdiam : diameter (rootNet k (by omega)).g ≤ 4*L k :=
    Gadget.net_diameter (show 1 ≤ nRoot k from N_pos k) (r_pos k)
      (show L k = nRoot k*r k from rfl) (rootLayer k (by omega))
  have htime : t ≤ T k := ht _ hdiam
  apply root_contradiction k hk12 P W t htime hw
  intro a b
  obtain ⟨hs,hc,_,hweights⟩ := rootNet_legal k (by omega) a b
  exact alg (n k) (rootNet k (by omega)) Gadget.netId (rootWeight k (by omega) a b)
    (rootSSSPSource k (by omega)) (n_ge_two k) hs hc (id_succ_ok (n k)) hweights

end
end Reach250.Root

/-- TCS500 #250 (official Prove2Me definition). -/
theorem solution : ¬ AtlasA.TCS6555 :=
  Reach250.sufficient_b_one Reach250.Root.no_linear_weights
