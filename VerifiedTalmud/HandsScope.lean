import VerifiedTalmud.Catalog

namespace Talmud.HandsScope
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:2:9.
MODELING: Compare contexts of transfer to the other hand under Rabbi and Joshua. Leave the separate distinction between contamination and disqualification aside. -/

def limited (p : Person) (sancta : Prop) := p=rabi ∧ sancta

def wide (p : Person) (sancta : Prop) (heave : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (sancta ∨ heave)

theorem onlyAddedContext (sancta : Prop) (heave : Prop) : wide «rabbi-yehoshua-b-hananyah» sancta heave ∧ ¬limited rabi sancta ↔ heave ∧ ¬sancta := by
  unfold limited wide at *
  grind

theorem sameAnswer (sancta : Prop) (heave : Prop) : sancta → (limited rabi sancta ↔ wide «rabbi-yehoshua-b-hananyah» sancta heave) ∧ limited rabi sancta := by
  unfold limited wide at *
  grind

end Talmud.HandsScope
