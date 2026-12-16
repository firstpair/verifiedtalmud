import VerifiedTalmud.Catalog
/-! 139a:1. For the bird described on 138b the Gemara rejects a completed verdict and places the case before judgment. The stated exception to sending away the mother depends on an outstanding court obligation in this case. -/
namespace Talmud.TheBirdAwaitingJudgment
open Catalog

def words : List String := ["בר", "קטלא", "הוא", "אלא", "דלא", "גמר", "דיניה", "ובעי", "לאתוייה", "לבי", "דינא", "וקיומי", "ביה", "(דברים", "יג,", "ו)", "ובערת", "הרע", "מקרבך"]

abbrev pending581 (caseOpen verdict : Bool) := caseOpen && !verdict

theorem textualCase (v : Bool) :
    ((words.drop 0).take 7 = ["בר", "קטלא", "הוא", "אלא", "דלא", "גמר", "דיניה"]) ∧
    (pending581 true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c v : Bool) :
    ((words.drop 7).take 4 = ["ובעי", "לאתוייה", "לבי", "דינא"]) ∧
    (pending581 c v = true ↔ c = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

end Talmud.TheBirdAwaitingJudgment
