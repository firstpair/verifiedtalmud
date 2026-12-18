import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnalogyRelease
open Catalog
set_option autoImplicit false

def available (p : Person) (t b a : Prop) := p=«rav-nachman-b-yaakov» ∧ ((t → b) ∧ (b → a))

def attribution16 : List String := ["מתקיף", "לה", "מר", "זוטרא", "ואימא", "ליקח", "לו", "ארון", "ותכריכים", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "ממנו", "מגופו", "רב", "אשי", "אמר", "לא", "נתתי", "דומיא", "דלא", "אכלתי", "מה", "להלן", "מגופו", "אף", "כאן", "מגופו"]
def attribution18 : List String := ["הך", "דרבי", "אבהו", "מדרב", "נחמן", "אמר", "רבה", "בר", "אבוה", "נפקא", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מאי", "דכתיב", "(במדבר", "יח,", "ח)", "ואני", "הנה", "נתתי", "לך", "את", "משמרת", "תרומותי", "בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "טהורה", "ואחת", "תרומה", "טמאה", "ואמר", "רחמנא", "לך", "שלך", "תהא", "להסקה", "תחת", "תבשילך:"]

def participant (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((attribution16.drop 2).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((attribution16.drop 10).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-ashi» then decide ((attribution16.drop 17).take 2 = ["רב", "אשי"]) else
  if p = «rabbah-b-avuha» then decide ((attribution18.drop 9).take 8 = ["נפקא", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]) else
  false

theorem derivation (t b a : Prop) (x : available «rav-nachman-b-yaakov» t b a) (y : t) : (participant «mar-zutra» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rav-ashi» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (b ∧ a) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

theorem necessity (t b a : Prop) (x : available «rav-nachman-b-yaakov» t b a) (y : ¬a) : (participant «mar-zutra» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rav-ashi» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (¬b ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

end Talmud.AnalogyRelease
