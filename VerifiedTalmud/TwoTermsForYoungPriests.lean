import VerifiedTalmud.Catalog
/-! 27a:1. In the distinction offered here the earlier watchmen have not reached eligibility for service. The young men in the Chamber of the Hearth have reached service age. The two designations coincide only when eligibility agrees. -/
namespace Talmud.TwoTermsForYoungPriests
open Catalog

def words : List String := ["פרחי", "כהונה", "אמרי", "אין", "התם", "דלא", "מטו", "למעבד", "עבודה", "קרי", "להו", "רובים", "הכא", "דמטו", "להו", "למעבד", "עבודה", "קרי", "להו", "פרחי"]

abbrev designation302 (eligible : Bool) := if eligible then "פרחי" else "רובים"

theorem textualCase (e : Bool) :
    ((words.drop 4).take 8 = ["התם", "דלא", "מטו", "למעבד", "עבודה", "קרי", "להו", "רובים"]) ∧
    (designation302 e = "רובים" ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 8 = ["הכא", "דמטו", "להו", "למעבד", "עבודה", "קרי", "להו", "פרחי"]) ∧
    (designation302 a = designation302 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoTermsForYoungPriests
