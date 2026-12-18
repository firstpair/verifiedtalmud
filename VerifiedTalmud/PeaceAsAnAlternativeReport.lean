import VerifiedTalmud.Catalog
/-! 115a:1. The question remains open here. Compare allowing a more favorable alternative story to overcome the presumption of error with retaining that presumption. The second possibility concerns an honest mistake. Hold the presumption fixed while varying availability of a more favorable report. -/
namespace Talmud.PeaceAsAnAlternativeReport
open Catalog

def words : List String := ["דאי", "בעיא", "אמרה", "שלום", "בעולם", "או", "דלמא", "כיון", "דאיחזקה", "אמרה", "בדדמי", "ולא", "אתי", "מה", "לי", "לשקר", "ומרע", "חזקתיה"]

abbrev credit2099 (presumed alternative : Bool) := !presumed || alternative

theorem textualCase (p a : Bool) :
    ((words.drop 0).take 5 = ["דאי", "בעיא", "אמרה", "שלום", "בעולם"] ∧
     (words.drop 11).take 7 = ["ולא", "אתי", "מה", "לי", "לשקר", "ומרע", "חזקתיה"]) ∧
    (credit2099 p a ≠ (!p) ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 5).take 6 = ["או", "דלמא", "כיון", "דאיחזקה", "אמרה", "בדדמי"]) ∧
    (credit2099 p true = credit2099 p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PeaceAsAnAlternativeReport
