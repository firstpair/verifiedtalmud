import VerifiedTalmud.Catalog

namespace Talmud.ClothReadiness
open Catalog

/- SOURCE: Shabbat 29a:8–9.
MODELING: Small cloths in the cited dispute, excluding the agreed case of actual discard. Compare susceptibility as readiness varies, without inferring which acts constitute readiness. -/

def susceptible (p : Person) (ready : Prop) := p=Person.eliezer ∨ (p=Person.akiva ∧ ready)

theorem readyCase (r : Prop) : (susceptible Person.akiva r ↔ susceptible Person.eliezer r) ↔ r := by
  have h : Person.akiva ≠ Person.eliezer := by decide
  simp [susceptible,h]

theorem other (r : Prop) : (susceptible Person.akiva r ↔ susceptible «rabbi-yehoshua-b-hananyah» r) ↔ ¬r := by
  have h : Person.akiva ≠ Person.eliezer := by decide
  have a : «rabbi-yehoshua-b-hananyah» ≠ Person.akiva := by decide
  have b : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  simp [susceptible,h,a,b]

end Talmud.ClothReadiness
