import Reach285.ArcSplit
import Reach285.OutputGap

/-! Finite graph samples, without any streaming-machine definitions. -/
namespace Reach285
open AtlasA
noncomputable section
variable {n : Nat}

/-- A finite law over valid labelled examples. One can use the positive support
as X. No graph or answer is given to the local maps. -/
structure Samples (s t : Fin n) (z : Bool) where
  X : Type
  [finiteX : Fintype X]
  μ : X → ℝ
  nonneg : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1
  left : X → List (Fin n × Fin n)
  right : X → List (Fin n × Fin n)
  graph : X → Graph n
  simple : ∀ i v, graph i v v = false
  order : ∀ i, (left i ++ right i).Perm (arcList (graph i))
  correct : ∀ i, reachable (graph i) s t ↔ z = true

attribute [instance] Samples.finiteX

end
end Reach285
