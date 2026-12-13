import VerifiedTalmud.Catalog

namespace Talmud.AuthorityAndResult
open Catalog

/- SOURCE: Yevamot 61b:14.
MODELING: Formalize Amram's rejection of Elazar as a controlling precedent. Distinguish rejecting a universal precedent from denying every possible independent basis. -/

def amram (p : Person) (binding : Prop) := p=«rav-amram» ∧ ¬binding

def alternative (caseApplies : Prop) (classified : Prop) (binding : Prop) (independent : Prop) := classified ↔ (binding ∧ caseApplies) ∨ independent

def stronger (caseApplies : Prop) (classified : Prop) (binding : Prop) := ¬binding ∧ caseApplies → ¬classified

theorem whereStrongerDenialMatters (caseApplies : Prop) (classified : Prop) (binding : Prop) : amram «rav-amram» binding → (¬stronger caseApplies classified binding ↔ caseApplies ∧ classified) := by
  unfold amram stronger at *
  grind

theorem countermodelToBlanketDenial (caseApplies : Prop) (classified : Prop) (binding : Prop) (independent : Prop) : amram «rav-amram» binding → alternative caseApplies classified binding independent → (classified ↔ independent) := by
  unfold amram alternative at *
  grind

end Talmud.AuthorityAndResult
