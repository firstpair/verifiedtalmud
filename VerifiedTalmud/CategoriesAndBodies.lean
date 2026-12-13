import VerifiedTalmud.Catalog

namespace Talmud.CategoriesAndBodies
open Catalog

/- SOURCE: Keritot 15a:3–5.
MODELING: Compare distinguishing multiplicity by legal names or by distinct bodies in Nahman bar Yitzhak's proposed explanation. These are potential grounds only. -/

def byName (labels : Prop) := labels

def byBody (p : Person) (bodies : Prop) := p=«rav-nahman-b-yitzhak» ∧ bodies

theorem distinctTests (labels : Prop) (bodies : Prop) : byBody «rav-nahman-b-yitzhak» bodies ∧ ¬byName labels ↔ bodies ∧ ¬labels := by
  unfold byName byBody at *
  grind

theorem whenComparisonTransfers (labels : Prop) (bodies : Prop) : (labels ∨ bodies) → (byName labels ↔ byBody «rav-nahman-b-yitzhak» bodies) → labels ∧ bodies := by
  unfold byName byBody at *
  grind

end Talmud.CategoriesAndBodies
