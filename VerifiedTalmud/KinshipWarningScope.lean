import VerifiedTalmud.Catalog

namespace Talmud.KinshipWarningScope
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:12.
MODELING: Model Haggai's proposed pair of warnings and the reply's counterfactual wording as sufficient premises only. The present text is not identified with that hypothetical. -/

def proposal (daughter : Prop) (granddaughter : Prop) := daughter ∧ granddaughter

def response (daughter : Prop) (granddaughter : Prop) (paired : Prop) := paired → daughter ∧ granddaughter

theorem failedInference (daughter : Prop) (granddaughter : Prop) (paired : Prop) : response daughter granddaughter paired ∧ ¬proposal daughter granddaughter ↔ ¬paired ∧ (¬daughter ∨ ¬granddaughter) := by
  unfold proposal response at *
  grind

theorem underdetermination (paired : Prop) : ¬paired → response True True paired ∧ response False True paired := by
  unfold response at *
  grind

end Talmud.KinshipWarningScope
