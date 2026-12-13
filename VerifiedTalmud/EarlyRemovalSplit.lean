import VerifiedTalmud.Catalog

namespace Talmud.EarlyRemovalSplit
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:6:1–2.
MODELING: When the fourteenth falls on the Sabbath compare Meir's early removal of both categories with the Sages' ordinary times and the third view. True means remove early. Do not resolve Elazar bar Tzadok's generation. -/

def allEarly (p : Person) (sacred : Prop) (ordinary : Prop) := p=«rabbi-meir» ∧ sacred ∧ ordinary

def noneEarly (sacred : Prop) (ordinary : Prop) := ¬sacred ∧ ¬ordinary

def split (sacred : Prop) (ordinary : Prop) := sacred ∧ ¬ordinary

theorem excludedSchedule (sacred : Prop) (ordinary : Prop) : allEarly «rabbi-meir» sacred ordinary ∨ noneEarly sacred ordinary ∨ split sacred ordinary ↔ (ordinary → sacred) := by
  unfold allEarly noneEarly split at *
  grind

theorem distinguishingTheMiddle (sacred : Prop) (ordinary : Prop) : (allEarly «rabbi-meir» sacred ordinary ∨ noneEarly sacred ordinary ∨ split sacred ordinary) → (¬(sacred ↔ ordinary) ↔ split sacred ordinary) := by
  unfold allEarly noneEarly split at *
  grind

end Talmud.EarlyRemovalSplit
