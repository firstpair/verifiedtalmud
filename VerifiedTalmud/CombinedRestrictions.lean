import VerifiedTalmud.Catalog

namespace Talmud.CombinedRestrictions
open Catalog

/- SOURCE: Shabbat 66b:9.
MODELING: Read Rav Aha bar Yaakov's conditions as joint exclusions in an ancient claim. Group the three visible and three audible events without asserting efficacy. -/

def eligible (p : Person) (sun : Prop) (moon : Prop) (rain : Prop) (iron : Prop) (bird : Prop) (steps : Prop) := p=«rav-aha-b-yaakov» ∧ ¬sun ∧ ¬moon ∧ ¬rain ∧ ¬iron ∧ ¬bird ∧ ¬steps

def seen (sun : Prop) (moon : Prop) (rain : Prop) := sun ∨ moon ∨ rain

def heard (iron : Prop) (bird : Prop) (steps : Prop) := iron ∨ bird ∨ steps

theorem blockingGroups (sun : Prop) (moon : Prop) (rain : Prop) (iron : Prop) (bird : Prop) (steps : Prop) : ¬eligible «rav-aha-b-yaakov» sun moon rain iron bird steps ↔ seen sun moon rain ∨ heard iron bird steps := by
  unfold eligible seen heard at *
  grind

theorem singleRemainingCondition (sun : Prop) (moon : Prop) (iron : Prop) (bird : Prop) (steps : Prop) : ¬sun → ¬moon → (¬(eligible «rav-aha-b-yaakov» sun moon True iron bird steps ↔ eligible «rav-aha-b-yaakov» sun moon False iron bird steps) ↔ ¬heard iron bird steps) := by
  unfold eligible heard at *
  grind

end Talmud.CombinedRestrictions
