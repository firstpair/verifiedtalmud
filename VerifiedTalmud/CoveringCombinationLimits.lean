import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 76b:19-20. One version reports Rabbi Yohanan combining skin and flesh while Rav Nahman suggests the stricter completion reading.
MODEL: Fix a positive qualifying amount of coverage and split it into flesh and skin. The stricter reading requires flesh to predominate. The fledgling case does not settle the rule for other birds.
-/
namespace Talmud.CoveringCombinationLimits
open Catalog

def test (v : Person) (f s : Nat) := 0<f+s ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rav-nachman-b-yaakov» ∧ s<f)

def attribution19 : List String := ["איכא", "דאמרי", "[אמר", "עולא]", "א\"ר", "יוחנן", "עור", "מצטרף", "לבשר", "א\"ל", "רב", "נחמן", "לעולא", "ולימא", "מר", "עור", "משלים", "לבשר", "לחומרא"]
def attribution20 : List String := ["א\"ל", "אנא", "עובדא", "ידענא", "דההוא", "בר", "גוזלא", "דהוה", "בי", "רבי", "יצחק", "דעור", "מצטרף", "לבשר", "הוה", "ואתא", "לקמיה", "דר'", "יוחנן", "ואכשריה", "א\"ל", "בר", "גוזלא", "קאמרת", "בר", "גוזלא", "דרכיך", "שאני"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((attribution19.drop 12).take 1 = ["לעולא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution20.drop 9).take 2 = ["רבי", "יצחק"]) else
  false

theorem criterion (f s : Nat) (h : test «rabbi-yochanan-b-napacha» f s) :
    (participant «ulla» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (¬test «rav-nachman-b-yaakov» f s ↔ 2*f≤f+s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (f s k : Nat) (h : test «rabbi-yochanan-b-napacha» f s) (q : k≤s) :
    (participant «ulla» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (test «rav-nachman-b-yaakov» (f+k) (s-k) ↔ s< f+2*k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.CoveringCombinationLimits
