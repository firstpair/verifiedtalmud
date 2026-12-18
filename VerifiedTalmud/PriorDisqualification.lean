import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriorDisqualification
open Catalog
set_option autoImplicit false

def first (p : Person) (b d : Prop) := p=«rav-huna-b-r-yehoshua» ∧ b ∨ p=«rav-yosef-b-chiyya» ∧ d

def attribution14 : List String := ["תנו", "רבנן", "(ויקרא", "כא,", "ט)", "ובת", "איש", "כהן", "כי", "תחל", "לזנות", "רבי", "אומר", "תחילה", "וכן", "הוא", "אומר", "ומת", "האיש", "אשר", "שכב", "עמה", "לבדו"]
def attribution15 : List String := ["מאי", "קאמר", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "רבי", "כר'", "ישמעאל", "סבירא", "ליה", "דאמר", "ארוסה", "יצאה", "לשריפה", "ולא", "נשואה", "והכי", "קאמר", "אם", "תחילת", "ביאה", "בזנות", "בשריפה", "אידך", "בחנק"]
def attribution17 : List String := ["אמר", "ליה", "רב", "ביבי", "בר", "אביי", "מר", "לא", "הכי", "אמר", "ומנו", "רב", "יוסף"]
def attribution18 : List String := ["ר'", "כר'", "מאיר", "ס\"ל", "דאמר", "נשאת", "לאחד", "מן", "הפסולין", "מיתתה", "בחנק"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution14.drop 11).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution15.drop 10).take 2 = ["ישמעאל", "סבירא"]) else
  if p = «rav-bivi-b-abaye» then decide ((attribution17.drop 2).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rabbi-meir» then decide ((attribution18.drop 2).take 2 = ["מאיר", "ס\"ל"]) else
  false

theorem separate (b d : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-bivi-b-abaye» = true ∧
     participant «rabbi-meir» = true) ∧
    ((first «rav-yosef-b-chiyya» b d ∧ ¬first «rav-huna-b-r-yehoshua» b d) ↔ d ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna-b-r-yehoshua» ≠ «rav-yosef-b-chiyya» := by decide
  unfold first at *
  grind

theorem agreement (b d : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-bivi-b-abaye» = true ∧
     participant «rabbi-meir» = true) ∧
    (((first «rav-yosef-b-chiyya» b d ↔ first «rav-huna-b-r-yehoshua» b d) ↔ (b ∧ d) ∨ (¬b ∧ ¬d))) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna-b-r-yehoshua» ≠ «rav-yosef-b-chiyya» := by decide
  unfold first at *
  grind

end Talmud.PriorDisqualification
