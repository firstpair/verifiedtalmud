import VerifiedTalmud.Catalog

namespace Talmud.AnimalFoodScope
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:11:3.
MODELING: Use the shared inclusion of animal food in the readings of Simeon and Akiva as a positive sufficient ground. Human and animal mark food uses, not exclusive natural classes. -/

def inclusion (p : Person) (human : Prop) (animal : Prop) (allowed : Prop) := p=«shimon-bar-yochai» ∧ (human ∨ animal → allowed)

def restricted (human : Prop) (allowed : Prop) := human → allowed

theorem independentBarleyExample (human : Prop) (animal : Prop) (allowed : Prop) : restricted human allowed ∧ ¬inclusion «shimon-bar-yochai» human animal allowed ↔ animal ∧ ¬human ∧ ¬allowed := by
  unfold inclusion restricted at *
  grind

theorem noClassificationByPermission (allowed : Prop) : allowed → inclusion «shimon-bar-yochai» True False allowed ∧ inclusion «shimon-bar-yochai» False True allowed := by
  unfold inclusion at *
  grind

end Talmud.AnimalFoodScope
