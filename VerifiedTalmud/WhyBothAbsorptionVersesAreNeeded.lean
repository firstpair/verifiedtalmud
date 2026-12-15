import VerifiedTalmud.Catalog
/-! 83a:9. Model the objection to generalizing from the soft meal offering. The other case is the meat of the sin offering. Treat the fat of the meat as the competing special explanation. Require independent coverage of both cases. -/
namespace Talmud.WhyBothAbsorptionVersesAreNeeded
open Catalog

def words : List String := ["ואיצטריך", "למכתב", "בחטאת", "ואיצטריך", "למכתב", "במנחה", "דאי", "כתב", "רחמנא", "במנחה", "משום", "דרכיכא", "בלעה", "אבל", "חטאת", "אימא", "לא", "ואי", "כתב", "רחמנא", "בחטאת", "משום", "דבשר", "אגב", "דשמן", "קדיר", "אבל", "מנחה", "אימא", "לא", "צריכא"]

abbrev covered (mealVerse sinVerse soft : Bool) := if soft then mealVerse else sinVerse

theorem textualCase (m : Bool) :
    ((words.drop 6).take 11 = ["דאי", "כתב", "רחמנא", "במנחה", "משום", "דרכיכא", "בלעה", "אבל", "חטאת", "אימא", "לא"]) ∧
    (covered true false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 17).take 14 = ["ואי", "כתב", "רחמנא", "בחטאת", "משום", "דבשר", "אגב", "דשמן", "קדיר", "אבל", "מנחה", "אימא", "לא", "צריכא"]) ∧
    ((covered m s true = true ∧ covered m s false = true) ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WhyBothAbsorptionVersesAreNeeded
