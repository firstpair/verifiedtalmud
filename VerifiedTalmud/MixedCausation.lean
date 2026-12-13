import VerifiedTalmud.Catalog

namespace Talmud.MixedCausation
open Catalog

/- SOURCE: Chullin 58a:4–7.
MODELING: In the proposed account of offspring from a tereifa, distinguish the additional permitted cause from the single cause in the egg case. Use the assumption that altar eligibility entails ordinary eligibility. -/

def ban (p : Person) (ordinary : Prop) := p=Person.eliezer ∧ ¬ordinary

def allowance (p : Person) (secondCause : Prop) (ordinary : Prop) (altar : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (secondCause → altar) ∧ (ordinary ↔ secondCause)

theorem singleCause (secondCause : Prop) (ordinary : Prop) (altar : Prop) : (altar → ordinary) → (ban Person.eliezer ordinary ∧ allowance «rabbi-yehoshua-b-hananyah» secondCause ordinary altar ↔ ¬secondCause ∧ ¬ordinary ∧ ¬altar) := by
  unfold ban allowance at *
  grind

theorem forceOfLeniency (secondCause : Prop) (ordinary : Prop) (altar : Prop) : secondCause → allowance «rabbi-yehoshua-b-hananyah» secondCause ordinary altar → ordinary ∧ altar ∧ ¬ban Person.eliezer ordinary := by
  unfold ban allowance at *
  grind

end Talmud.MixedCausation
