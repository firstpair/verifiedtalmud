import VerifiedTalmud.Catalog
/-! 47b:9–10. For this constructed grave the designation for his father is enough to preclude the stated use even though burial occurred elsewhere. Actual burial removes the permission. Both replies restrict the examples to constructed graves and do not decide the question about natural ground by these examples. -/
namespace Talmud.ConstructedGravesInTwoObjections
open Catalog

def paragraph9 : List String := ["מיתיבי", "החוצב", "קבר", "לאביו", "והלך", "וקברו", "במקום", "אחר", "הרי", "זה", "לא", "יקבר", "בו", "עולמית", "הכא", "במאי", "עסקינן", "בקבר", "בנין"]
def paragraph10 : List String := ["תא", "שמע", "קבר", "חדש", "מותר", "בהנאה", "הטיל", "בו", "נפל", "אסור", "בהנאה", "הכא", "נמי", "בקבר", "בנין"]

def words : List String := paragraph9 ++ paragraph10
abbrev benefit124 (designated used : Bool) := !designated && !used

theorem textualCase  :
    ((words.drop 1).take 3 = ["החוצב", "קבר", "לאביו"] ∧
     (words.drop 5).take 3 = ["וקברו", "במקום", "אחר"] ∧
     (words.drop 10).take 4 = ["לא", "יקבר", "בו", "עולמית"] ∧
     (words.drop 14).take 5 = ["הכא", "במאי", "עסקינן", "בקבר", "בנין"]) ∧
    (benefit124 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 21).take 4 = ["קבר", "חדש", "מותר", "בהנאה"] ∧
     (words.drop 25).take 5 = ["הטיל", "בו", "נפל", "אסור", "בהנאה"] ∧
     (words.drop 30).take 4 = ["הכא", "נמי", "בקבר", "בנין"]) ∧
    (benefit124 false u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ConstructedGravesInTwoObjections
