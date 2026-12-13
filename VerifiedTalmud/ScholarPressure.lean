import VerifiedTalmud.Catalog

namespace Talmud.ScholarPressure
open Catalog

/- SOURCE: Sotah 49a:5–6.
MODELING: Abbahu’s promise and Aha’s addition for a scholar studying despite poverty. Model Aha as adding to the first promise, without substituting it. -/

def first (p : Person) (scholar : Prop) (poor : Prop) (glory : Prop) := p=«rabbi-abahu» ∧ (scholar ∧ poor → glory)

def both (p : Person) (scholar : Prop) (poor : Prop) (glory : Prop) (access : Prop) := p=«rabbi-aha-b-rabbi-hanina» ∧ (scholar ∧ poor → glory ∧ access)

theorem furtherConsequence (scholar : Prop) (poor : Prop) (glory : Prop) (access : Prop) : both «rabbi-aha-b-rabbi-hanina» scholar poor glory access → first «rabbi-abahu» scholar poor glory := by
  unfold first both at *
  grind

theorem additionalConstraint (scholar : Prop) (poor : Prop) (glory : Prop) (access : Prop) : first «rabbi-abahu» scholar poor glory ∧ ¬both «rabbi-aha-b-rabbi-hanina» scholar poor glory access ↔ scholar ∧ poor ∧ glory ∧ ¬access := by
  unfold first both at *
  grind

end Talmud.ScholarPressure
