import VerifiedTalmud.Catalog

namespace Talmud.InterveningDivorce
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:1:9.
MODELING: In the one-widow sequence compare the two consequences proposed for a further declaration. Treat agreement with Gamliel as a question. -/

def scenario (effective : Prop) (released : Prop) := (effective → ¬released) ∧ (¬effective → released)

def gamliel (p : Person) (effective : Prop) := p=«rabban-gamliel» ∧ ¬effective

theorem observableResult (effective : Prop) (released : Prop) : scenario effective released → (released ↔ gamliel «rabban-gamliel» effective) := by
  unfold scenario gamliel at *
  grind

theorem noPredeterminedAnswer  : scenario False True ∧ scenario True False := by
  unfold scenario at *
  grind

end Talmud.InterveningDivorce
