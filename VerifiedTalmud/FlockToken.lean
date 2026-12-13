import VerifiedTalmud.Catalog

namespace Talmud.FlockToken
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:4:5.
MODELING: Use the acquisition implication reported by Lakish from Yannai separately for each interpretation of the delivered object. Acquisition might also have another cause. -/

def delivery (p : Person) (staff : Prop) (acquired : Prop) := p=«rabbi-yannai» ∧ (staff → acquired)

def robust (staff : Prop) (whistle : Prop) (leader : Prop) (acquired : Prop) := (staff → acquired) ∧ (whistle → acquired) ∧ (leader → acquired)

theorem testingAllReadings (staff : Prop) (whistle : Prop) (leader : Prop) (acquired : Prop) : ¬acquired → (robust staff whistle leader acquired ↔ ¬staff ∧ ¬whistle ∧ ¬leader) := by
  unfold robust at *
  grind

theorem whenReadingsMatter (staff : Prop) (whistle : Prop) (leader : Prop) (acquired : Prop) : staff → ¬whistle → ¬leader → delivery «rabbi-yannai» staff acquired → acquired ∧ delivery «rabbi-yannai» whistle False ∧ delivery «rabbi-yannai» leader False := by
  unfold delivery at *
  grind

end Talmud.FlockToken
