import VerifiedTalmud.Catalog
/-! 70a:5. Nothing. Generally. -/
namespace Talmud.MinorWifeActionsNothing
open Catalog

def words : List String := ["ממאי", "מדקתני", "אין", "מעשה", "קטנה", "כלום", "ודלמא", "היכא", "דאיכא", "שליש", "שאני", "א\"כ", "ליתני", "אבל", "בקטנה", "יעשה", "שליש", "מה", "שהושלש", "בידו", "מאי", "אין", "מעשה", "קטנה", "כלום", "שמע", "מינה", "אפילו", "בעלמא:"]

abbrev valid5015 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 4 = ["אין", "מעשה", "קטנה", "כלום"]) ∧
    (valid5015 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["שמע", "מינה", "אפילו", "בעלמא:"]) ∧
    (valid5015 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWifeActionsNothing
