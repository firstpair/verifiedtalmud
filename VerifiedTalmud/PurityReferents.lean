import VerifiedTalmud.Catalog

namespace Talmud.PurityReferents
open Catalog

/- SOURCE: Shabbat 66b:5.
MODELING: Test direct coverage by the purity clause under three suggested meanings. No implication for the independent status of objects outside its wording. -/

def abahu (p : Person) (toy : Prop) := p=«rabbi-abahu» ∧ toy

def alternatives (stilts : Prop) (mask : Prop) := stilts ∨ mask

theorem exclusiveEvidence (toy : Prop) (stilts : Prop) (mask : Prop) : abahu «rabbi-abahu» toy ∧ ¬alternatives stilts mask ↔ toy ∧ ¬stilts ∧ ¬mask := by
  unfold abahu alternatives at *
  grind

theorem noSharedExample (toy : Prop) (stilts : Prop) (mask : Prop) : ¬(toy ∧ stilts) → ¬(toy ∧ mask) → abahu «rabbi-abahu» toy → ¬alternatives stilts mask := by
  unfold abahu alternatives at *
  grind

end Talmud.PurityReferents
