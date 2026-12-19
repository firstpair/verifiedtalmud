import VerifiedTalmud.Catalog
/-! 21a:20. The flag says so; then no difference. Ask even about firstborn. -/
namespace Talmud.FirstSanctityForTheFuture
open Catalog

def words : List String := ["ומאי", "קסבר", "אי", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "ל\"ש", "בכור", "ולא", "שנא", "מעשר", "בני", "הבאה", "נינהו", "ואי", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא", "אפילו", "בכור", "נמי", "תיבעי", "לך"]

abbrev differ3792 (future : Bool) : Bool := !future

theorem textualCase  :
    ((words.drop 2).take 9 = ["אי", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (differ3792 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["אפילו", "בכור", "נמי", "תיבעי", "לך"]) ∧
    (differ3792 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstSanctityForTheFuture
