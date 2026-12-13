import VerifiedTalmud.Catalog

namespace Talmud.CredibilityReversal
open Catalog

/- SOURCE: Bekhorot 36a:12–15.
MODELING: Compare Rabbi Yehoshua's initial answer to the questioner with his public reply and Rabban Gamliel's answer. Record responses without inferring a change of conviction. -/

def first (p : Person) (privateYes : Prop) (publicYes : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ privateYes ∧ ¬publicYes

def second (p : Person) (otherYes : Prop) := p=«rabban-gamliel» ∧ ¬otherYes

theorem shiftInAgreement (privateYes : Prop) (publicYes : Prop) (otherYes : Prop) : first «rabbi-yehoshua-b-hananyah» privateYes publicYes → second «rabban-gamliel» otherYes → ¬(privateYes ↔ otherYes) ∧ (publicYes ↔ otherYes) := by
  unfold first second at *
  grind

theorem anyStableComparator (privateYes : Prop) (publicYes : Prop) (otherYes : Prop) : first «rabbi-yehoshua-b-hananyah» privateYes publicYes → ¬((privateYes ↔ otherYes) ↔ (publicYes ↔ otherYes)) := by
  unfold first at *
  grind

end Talmud.CredibilityReversal
