import VerifiedTalmud.Catalog

namespace Talmud.GoldenCityPrecedent
open Catalog

/- SOURCE: Shabbat 138a:3–5.
MODELING: Test the general objection that liability and permission cannot occur in opposing opinions. Yosef’s jewelry comparison targets that premise, not the strainer verdict itself. -/

def restricted (strictStrain : Prop) (allowStrain : Prop) := strictStrain → ¬allowStrain

def objection (p : Person) (strictStrain : Prop) (allowStrain : Prop) (strictGold : Prop) (allowGold : Prop) := p=«rav-sheshet» ∧ ¬(strictStrain ∧ allowStrain) ∧ ¬(strictGold ∧ allowGold)

def precedent (p : Person) (strictGold : Prop) (allowGold : Prop) := p=«rav-yosef-b-chiyya» ∧ strictGold ∧ allowGold

theorem counterexample (strictStrain : Prop) (allowStrain : Prop) (strictGold : Prop) (allowGold : Prop) : precedent «rav-yosef-b-chiyya» strictGold allowGold → ¬objection «rav-sheshet» strictStrain allowStrain strictGold allowGold := by
  unfold objection precedent at *
  grind

theorem restrictedObjection (strictStrain : Prop) (allowStrain : Prop) (strictGold : Prop) (allowGold : Prop) : precedent «rav-yosef-b-chiyya» strictGold allowGold → ¬objection «rav-sheshet» strictStrain allowStrain strictGold allowGold ∧ (restricted strictStrain True ↔ ¬strictStrain) := by
  unfold restricted objection precedent at *
  grind

end Talmud.GoldenCityPrecedent
