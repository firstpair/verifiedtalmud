import VerifiedTalmud.Catalog
/-! 2b:4. True selects the common-purpose answer. Both offerings address impurity of the Temple and sacred items. Compare the objection and reply solely on the stated purpose criterion. -/
namespace Talmud.SharedPurposeOfFestivalGoats
open Catalog

def words : List String := ["אמרו", "לו", "מהו", "שיקרבו", "זה", "בזה", "אמר", "להן", "יקרבו", "אמרו", "לו", "הואיל", "ואין", "כפרתן", "שוה", "היאך", "קרבין", "זה", "בזה", "אמר", "להם", "כולן", "באין", "לכפר", "על", "טומאת", "מקדש", "וקדשיו"]

abbrev accepts (broad common exactScope : Bool) := common && (broad || exactScope)

theorem textualCase  :
    ((words.drop 2).take 7 = ["מהו", "שיקרבו", "זה", "בזה", "אמר", "להן", "יקרבו"] ∧
     (words.drop 11).take 4 = ["הואיל", "ואין", "כפרתן", "שוה"] ∧
     (words.drop 21).take 7 = ["כולן", "באין", "לכפר", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (accepts true true false = true ∧ accepts false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c e : Bool) :
    ((words.drop 12).take 7 = ["ואין", "כפרתן", "שוה", "היאך", "קרבין", "זה", "בזה"] ∧
     (words.drop 21).take 7 = ["כולן", "באין", "לכפר", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (accepts true c e ≠ accepts false c e ↔ c = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.SharedPurposeOfFestivalGoats
