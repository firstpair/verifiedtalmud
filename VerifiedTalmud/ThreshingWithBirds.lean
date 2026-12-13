import VerifiedTalmud.Catalog

namespace Talmud.ThreshingWithBirds
open Catalog

/- SOURCE: Bava Metzia 91b:6–7.
MODELING: In Rabbah bar Huna's unresolved question compare two candidate readings of Yose son of Yehuda. The result concerns the labor test alone. -/

def effort (p : Person) (allForce : Prop) (qualifies : Prop) := p=«rabbah-b-rav-huna» ∧ (qualifies ↔ allForce)

def limbs (p : Person) (handsFeet : Prop) (qualifies : Prop) := p=«rabbi-yose-b-yehudah» ∧ (qualifies ↔ handsFeet)

theorem illustratedSplit (allForce : Prop) (handsFeet : Prop) (qualifies : Prop) : allForce → ¬handsFeet → (effort «rabbah-b-rav-huna» allForce qualifies ↔ ¬limbs «rabbi-yose-b-yehudah» handsFeet qualifies) := by
  unfold effort limbs at *
  grind

theorem noDiscriminationInOrdinaryCase (allForce : Prop) (handsFeet : Prop) (qualifies : Prop) : (allForce ↔ handsFeet) → (effort «rabbah-b-rav-huna» allForce qualifies ↔ limbs «rabbi-yose-b-yehudah» handsFeet qualifies) := by
  unfold effort limbs at *
  grind

end Talmud.ThreshingWithBirds
