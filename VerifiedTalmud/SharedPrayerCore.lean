import VerifiedTalmud.Catalog

namespace Talmud.SharedPrayerCore
open Catalog

/- SOURCE: Berakhot 29b:12–13.
MODELING: Track content of the two short prayers. Treat the two words for the appeal as independently detectable and use a common petition and closing. -/

def joshua (p : Person) (cry : Prop) (haste : Prop) (closing : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ cry ∧ haste ∧ closing

def other (shout : Prop) (haste : Prop) (closing : Prop) := shout ∧ haste ∧ closing

theorem whereTheyDiffer (cry : Prop) (shout : Prop) (haste : Prop) (closing : Prop) : ¬(joshua «rabbi-yehoshua-b-hananyah» cry haste closing ↔ other shout haste closing) ↔ haste ∧ closing ∧ ¬(cry ↔ shout) := by
  unfold joshua other at *
  grind

theorem commonOmission (cry : Prop) (shout : Prop) (haste : Prop) (closing : Prop) : cry ∨ shout → (¬joshua «rabbi-yehoshua-b-hananyah» cry haste closing ∧ ¬other shout haste closing ↔ ¬haste ∨ ¬closing) := by
  unfold joshua other at *
  grind

end Talmud.SharedPrayerCore
