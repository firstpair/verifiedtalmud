import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CollectiveSeal
open Catalog
set_option autoImplicit false

def available (p : Person) (c t : Prop) := p=«rav» ∧ (c ∨ t)

def attribution10 : List String := ["אמר", "רב", "שמואל", "בר", "איניא", "משמיה", "דרב", "מניין", "לגזר", "דין", "של", "צבור", "שאינו", "נחתם", "אינו", "נחתם", "והכתיב", "(ירמיהו", "ב,", "כב)", "נכתם", "עונך", "לפני", "אלא", "אע\"ג", "שנחתם", "נקרע", "שנאמר", "(דברים", "ד,", "ז)", "כה'", "אלהינו", "בכל", "קראנו", "אליו"]
def attribution11 : List String := ["והכתיב", "(ישעיהו", "נה,", "ו)", "דרשו", "ה'", "בהמצאו", "התם", "ביחיד", "הכא", "בצבור"]

def participant (p : Person) : Bool :=
  if p = «rebbi-samuel-b-inaya» then decide ((attribution10.drop 1).take 4 = ["רב", "שמואל", "בר", "איניא"]) else
  if p = «jeremiah» then decide ((attribution10.drop 17).take 3 = ["(ירמיהו", "ב,", "כב)"]) else
  if p = «isaiah» then decide ((attribution11.drop 1).take 3 = ["(ישעיהו", "נה,", "ו)"]) else
  false

theorem scope (t : Prop) : (participant «rebbi-samuel-b-inaya» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    ((available «rav» True t ∧ ¬ available «rav» False t) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

theorem constant (c : Prop) : (participant «rebbi-samuel-b-inaya» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    ((available «rav» c True ∧ available «rav» c False) ↔ c) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

end Talmud.CollectiveSeal
