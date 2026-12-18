import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeepingJuice
open Catalog
set_option autoImplicit false

def reports (p : Person) (h j q : Prop) := p=«abaye» ∧ (h ∧ (q → j))

def attribution4 : List String := ["חלות", "דבש:", "כי", "אתא", "רב", "הושעיא", "מנהרדעא", "אתא", "ואייתי", "מתניתא", "בידיה", "זיתים", "וענבים", "שריסקן", "מע\"ש", "ויצאו", "מעצמן", "אסורין", "ור\"א", "ור\"ש", "מתירין"]
def attribution5 : List String := ["אמר", "רב", "יוסף", "גברא", "יתירא", "אתא", "לאשמעינן", "א\"ל", "אביי", "טובא", "קמ\"ל", "דאי", "ממתניתין", "הוה", "אמינא", "התם", "הוא", "דמעיקרא", "אוכלא", "ולבסוף", "אוכלא", "אבל", "הכא", "דמעיקרא", "אוכלא", "ולבסוף", "משקה", "אימא", "לא", "קמ\"ל:"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution4.drop 4).take 2 = ["רב", "הושעיא"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution4.drop 18).take 1 = ["ור\"א"]) else
  if p = «shimon-bar-yochai» then decide ((attribution4.drop 19).take 1 = ["ור\"ש"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution5.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem novel (h j : Prop) (x : reports «abaye» h j False) (z : ¬j) : (participant «rav-hoshaya» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (h ∧ ¬reports «abaye» h j True) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

theorem difference (h j : Prop) : (participant «rav-hoshaya» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((reports «abaye» h j False ∧ ¬reports «abaye» h j True) ↔ h ∧ ¬j) := by
  refine ⟨by decide, ?_⟩
  unfold reports at *
  grind

end Talmud.SeepingJuice
