import VerifiedTalmud.Catalog

namespace Talmud.CoWifeReports
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:12.
MODELING: Compare Zeira's two co-wife cases with the general exception transmitted in the name of Rabbi Yohanan. Suspected and divorced characterize the other wife. Consider disjoint categories in comparing the reports. -/

def pair (p : Person) (suspected : Prop) (divorced : Prop) (permitted : Prop) := p=«rav-zera» ∧ (suspected → ¬permitted) ∧ (divorced → permitted)

def allExcept (p : Person) (suspected : Prop) (permitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (permitted ↔ ¬suspected)

theorem coverageOfCases (suspected : Prop) (divorced : Prop) (permitted : Prop) : ¬(suspected ↔ divorced) → (pair «rav-zera» suspected divorced permitted ↔ allExcept «rabbi-yochanan-b-napacha» suspected permitted) := by
  unfold pair allExcept at *
  grind

theorem addedReach (suspected : Prop) (divorced : Prop) (permitted : Prop) : pair «rav-zera» suspected divorced permitted ∧ ¬allExcept «rabbi-yochanan-b-napacha» suspected permitted ↔ ¬suspected ∧ ¬divorced ∧ ¬permitted := by
  unfold pair allExcept at *
  grind

end Talmud.CoWifeReports
