import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AgeWording
open Catalog
set_option autoImplicit false

def wording (p : Person) (m y a : Prop) := p=«rabbi-meir» ∧ (¬a ∧ (¬m ∨ y))

def attribution4 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "זו", "דברי", "ר\"מ", "אבל", "חכמים", "אומרים", "נערה", "המאורסה", "אפי'", "קטנה", "במשמע"]
def attribution5 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ממאי", "דמתני'", "ר\"מ", "היא", "ולמעוטי", "קטנה", "נמי", "דילמא", "רבנן", "היא", "ולמעוטי", "בוגרת", "ותו", "לא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution4.drop 3).take 3 = ["אמר", "רב", "זו"]) else
  if p = «rav-aha-of-difti» then decide ((attribution5.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-unspecified» then decide ((attribution5.drop 4).take 1 = ["לרבינא"]) else
  false

theorem gap (y a : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-aha-of-difti» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((wording «rabbi-meir» False y a ∧ ¬wording «rabbi-meir» True y a) ↔ ¬a ∧ ¬y) := by
  refine ⟨by decide, ?_⟩
  unfold wording at *
  grind

theorem agreement (y a : Prop) (x : a → y) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-aha-of-difti» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((wording «rabbi-meir» False y a ↔ wording «rabbi-meir» True y a) ↔ y) := by
  refine ⟨by decide, ?_⟩
  unfold wording at *
  grind

end Talmud.AgeWording
