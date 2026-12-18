import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MealJourney
open Catalog
set_option autoImplicit false

def invitation (p : Person) (d : Nat) (b : Prop) := (p=«rav» ∨ p=«rav-huna») ∧ (d≤1 ∨ b ∧ d≤3)

def attribution5 : List String := ["אמר", "ליה", "רב", "לחייא", "בריה", "וכן", "אמר", "ליה", "רב", "הונא", "לרבה", "בריה", "מזמנים", "לך", "למיכל", "דייסא", "עד", "פרסה", "למיכל", "בישרא", "דתורא", "עד", "תלתא", "פרסין", "אמר", "ליה", "רב", "לחייא", "בריה", "וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "כל", "מידעם", "לא", "תפלוט", "קמיה", "רבך", "לבר", "מן", "קרא", "ודייסא", "שהן", "דומין", "לפתילתא", "של", "אבר", "ואפילו", "קמי", "שבור", "מלכא", "פלוט"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((attribution5.drop 3).take 4 = ["לחייא", "בריה", "וכן", "אמר"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution5.drop 10).take 3 = ["לרבה", "בריה", "מזמנים"]) else
  if p = «king-shapur» then decide ((attribution5.drop 52).take 2 = ["שבור", "מלכא"]) else
  false

theorem change (d : Nat) : (participant «rav-hiyya-b-rav» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «king-shapur» = true) ∧
    ((invitation «rav» d True ∧ ¬invitation «rav-huna» d False) ↔ 1<d ∧ d≤3) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold invitation at *
  grind

theorem far (d : Nat) (b : Prop) (x : 1<d) (y : invitation «rav-huna» d b) : (participant «rav-hiyya-b-rav» = true ∧
     participant «rabbah-b-rav-huna» = true ∧
     participant «king-shapur» = true) ∧
    (b ∧ invitation «rav» (d-1) False ↔ d=2) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold invitation at *
  grind

end Talmud.MealJourney
