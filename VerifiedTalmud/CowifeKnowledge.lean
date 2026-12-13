import VerifiedTalmud.Catalog

namespace Talmud.CowifeKnowledge
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:1:5.
MODELING: Test identification of the route of release rather than mere existence of one. Both proposed analogies use this requirement. Assume knowledge is sound. -/

def actual (pregnancy : Prop) (act : Prop) := pregnancy ∨ act

def identified (knownPregnancy : Prop) (knownAct : Prop) := knownPregnancy ∨ knownAct

def sound (pregnancy : Prop) (act : Prop) (knownPregnancy : Prop) (knownAct : Prop) := (knownPregnancy → pregnancy) ∧ (knownAct → act)

theorem solePossibleRoute (pregnancy : Prop) (act : Prop) (knownPregnancy : Prop) (knownAct : Prop) : sound pregnancy act knownPregnancy knownAct → ¬pregnancy → (identified knownPregnancy knownAct ↔ knownAct) := by
  unfold identified sound at *
  grind

theorem certaintyGap (pregnancy : Prop) (act : Prop) : ¬(pregnancy ↔ act) → actual pregnancy act ∧ sound pregnancy act False False ∧ ¬identified False False := by
  unfold actual identified sound at *
  grind

end Talmud.CowifeKnowledge
