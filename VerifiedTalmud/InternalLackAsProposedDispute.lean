import VerifiedTalmud.Catalog
/-! 39b:8. Assume an actual loss. Under the first proposed view it need not be visible. Under the second reading an internal loss is excluded. The Gemara is proposing a possible explanation. -/
namespace Talmud.InternalLackAsProposedDispute
open Catalog

def words : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "חסרון", "מבפנים", "שמיה", "חסרון", "ומר", "סבר", "לא", "שמיה", "חסרון"]

abbrev lack538 (countInternal external : Bool) := external || countInternal

theorem textualCase  :
    ((words.drop 4).take 6 = ["דמר", "סבר", "חסרון", "מבפנים", "שמיה", "חסרון"]) ∧
    (lack538 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 10).take 5 = ["ומר", "סבר", "לא", "שמיה", "חסרון"]) ∧
    (lack538 true e ≠ lack538 false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.InternalLackAsProposedDispute
