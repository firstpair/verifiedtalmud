import VerifiedTalmud.Catalog
/-! 95b:1. For the second Pesaḥ the comparison selects one of two rules. The prohibition on eating raw meat directly concerns the offering. The possession of leaven is external. The proposal to reverse inclusion and exclusion fails precisely because the intrinsic command takes priority. -/
namespace Talmud.PriorityForTheOfferingItself
open Catalog

def words : List String := ["מאי", "קא", "מרבה", "(שמות", "יב,", "ט)", "אל", "תאכלו", "ממנו", "נא", "בפרטיה", "מאי", "קא", "ממעטי", "(שמות", "לד,", "כה)", "לא", "תשחט", "על", "חמץ", "דם", "זבחי", "איפוך", "אנא", "מצוה", "דגופיה", "עדיף:"]

abbrev preference791 (rawIncluded leavenIncluded : Bool) := (rawIncluded != leavenIncluded) && rawIncluded

theorem textualCase  :
    ((words.drop 6).take 4 = ["אל", "תאכלו", "ממנו", "נא"] ∧
     (words.drop 17).take 6 = ["לא", "תשחט", "על", "חמץ", "דם", "זבחי"]) ∧
    (preference791 true false = true ∧ preference791 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r l : Bool) :
    ((words.drop 23).take 5 = ["איפוך", "אנא", "מצוה", "דגופיה", "עדיף:"]) ∧
    (preference791 r l = true ↔ r = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.PriorityForTheOfferingItself
