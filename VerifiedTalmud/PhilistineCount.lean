import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PhilistineCount
open Catalog
set_option autoImplicit false

def lords (p : Person) (n x : Nat) := p=«rabbi-yonatan» ∧ n=6 ∧ n=5+x ∨ p=«rav» ∧ n+1=6 ∧ n=5+x

def attribution9 : List String := ["(יהושע", "יג,", "ג)", "(ואת)", "חמשת", "סרני", "פלשתים", "העזתי", "והאשדודי", "האשקלוני", "הגתי", "והעקרוני", "והעוים", "אמר", "חמשה", "וחשיב", "שיתא", "אמר", "ר'", "יונתן", "ארונקי", "שלהן", "חמשה", "א\"ל", "רב", "חסדא", "לר'", "תחליפא", "בר", "אבינא", "כתוב", "ארונקי", "באגדתיך", "ופרשה", "ופליגא", "דרב", "דאמר", "רב", "עוים", "מתימן", "באו"]

def participant (p : Person) : Bool :=
  if p = «joshua» then decide ((attribution9.drop 0).take 1 = ["(יהושע"]) else
  if p = «rav-chisda» then decide ((attribution9.drop 24).take 2 = ["רב", "חסדא"]) else
  if p = «rav-tahlifa-b-avina» then decide ((attribution9.drop 26).take 4 = ["לר'", "תחליפא", "בר", "אבינא"]) else
  false

theorem filter (n x : Nat) (h : lords «rabbi-yonatan» n x ∨ lords «rav» n x) : (participant «joshua» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-tahlifa-b-avina» = true) ∧
    ((6-n)+x=1 ∧ (x=1 ↔ n=6)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold lords at *
  grind

theorem agreement (n x m y : Nat) (a : lords «rabbi-yonatan» n x) (b : lords «rav» m y) : (participant «joshua» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-tahlifa-b-avina» = true) ∧
    (n=m+1 ∧ n-x=m-y ∧ x=y+1) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold lords at *
  grind

end Talmud.PhilistineCount
