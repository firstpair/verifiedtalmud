import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CredibilityReversal
open Catalog

/- SOURCE: Bekhorot 36a:12–15.
MODELING: Compare Rabbi Yehoshua's initial answer to the questioner with his public reply and Rabban Gamliel's answer. Record responses without inferring a change of conviction. -/

def first (p : Person) (privateYes : Prop) (publicYes : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ privateYes ∧ ¬publicYes

def second (p : Person) (otherYes : Prop) := p=«rabban-gamliel» ∧ ¬otherYes

def attribution12 : List String := ["רבי", "צדוק", "הוה", "ליה", "בוכרא", "רמא", "ליה", "שערי", "בסלי", "בהדי", "דקאכיל", "איבזע", "שיפתיה", "אתא", "לקמיה", "דרבי", "יהושע", "אמר", "ליה", "כלום", "חילקנו", "בין", "חבר", "לעם", "הארץ", "אמר", "לו", "רבי", "יהושע", "הן"]

def participant (p : Person) : Bool :=
  if p = «tzadok-bekhorot-36a» then decide ((attribution12.drop 0).take 2 = ["רבי", "צדוק"]) else
  false

theorem shiftInAgreement (privateYes : Prop) (publicYes : Prop) (otherYes : Prop) : (participant «tzadok-bekhorot-36a» = true) ∧
    (first «rabbi-yehoshua-b-hananyah» privateYes publicYes → second «rabban-gamliel» otherYes → ¬(privateYes ↔ otherYes) ∧ (publicYes ↔ otherYes)) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem anyStableComparator (privateYes : Prop) (publicYes : Prop) (otherYes : Prop) : (participant «tzadok-bekhorot-36a» = true) ∧
    (first «rabbi-yehoshua-b-hananyah» privateYes publicYes → ¬((privateYes ↔ otherYes) ↔ (publicYes ↔ otherYes))) := by
  refine ⟨by decide, ?_⟩
  unfold first at *
  grind

end Talmud.CredibilityReversal
