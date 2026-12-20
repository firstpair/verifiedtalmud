import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoTermsForYoungPriests
/-! 26b:10. Use the answer on the next side to encode the terms by eligibility for service. A difference of terminology detects a difference of eligibility in this two-group comparison. Both sets are described as young. Within that common description the term used of the second group picks out those ready for service. -/
namespace Talmud.WatchmenAndServiceAge
open Catalog

def words : List String := ["פרחי", "כהונה", "איש", "כסותו", "בארץ:", "אמאי", "התם", "קרי", "להו", "רובים", "הכא", "קרי", "להו"]
def context27ap1 : List String := ["פרחי", "כהונה", "אמרי", "אין", "התם", "דלא", "מטו", "למעבד", "עבודה", "קרי", "להו", "רובים", "הכא", "דמטו", "להו", "למעבד", "עבודה", "קרי", "להו", "פרחי"]
def context25bp1 : List String := ["מתני׳", "בשלשה", "מקומות", "הכהנים", "שומרים", "בבית", "המקדש", "בית", "אבטינס", "בית", "הניצוץ", "בית", "המוקד", "בבית", "אבטינס", "ובבית", "הניצוץ", "היו", "עליות", "הרובים", "שומרים", "שם"]


abbrev designation := TwoTermsForYoungPriests.designation302

theorem serviceThreshold (x y : Bool) :
    ((context27ap1.drop 4).take 5 = ["התם", "דלא", "מטו", "למעבד", "עבודה"] ∧
     (context25bp1.drop 19).take 3 = ["הרובים", "שומרים", "שם"] ∧
     (words.drop 5).take 5 = ["אמאי", "התם", "קרי", "להו", "רובים"]) ∧
    (designation x = "רובים" ∧ designation x ≠ designation y ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem theSecondGroup (young x : Bool) :
    ((context27ap1.drop 0).take 2 = ["פרחי", "כהונה"] ∧
     (context27ap1.drop 4).take 5 = ["התם", "דלא", "מטו", "למעבד", "עבודה"] ∧
     (words.drop 0).take 5 = ["פרחי", "כהונה", "איש", "כסותו", "בארץ:"] ∧
     (words.drop 10).take 3 = ["הכא", "קרי", "להו"]) ∧
    ((young && decide (designation x = "פרחי")) = true ↔ young = true ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases young <;> cases x <;> decide

end Talmud.WatchmenAndServiceAge
