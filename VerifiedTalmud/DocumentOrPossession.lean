import VerifiedTalmud.Catalog

namespace Talmud.DocumentOrPossession
open Catalog

/- SOURCE: Kiddushin 16a:4–7.
MODELING: Treat the two candidates as exhaustive for this comparison. One analogy includes a mode and one limitation excludes a mode. The added marriage test disqualifies possession. -/

def allocation (document : Prop) (possession : Prop) := (document ∨ possession) ∧ ¬(document ∧ possession)

def aha (p : Person) (document : Prop) (possession : Prop) := p=«rav-aha-b-yaakov» ∧ document ∧ ¬possession

theorem valueOfTheAddedTest (document : Prop) (possession : Prop) : allocation document possession → ((¬possession) ↔ aha «rav-aha-b-yaakov» document possession) := by
  unfold allocation aha at *
  grind

theorem unresolvedWithoutTheComparison  : allocation False True ∧ ¬aha «rav-aha-b-yaakov» False True := by
  unfold allocation aha at *
  grind

end Talmud.DocumentOrPossession
