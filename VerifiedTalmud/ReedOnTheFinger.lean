import VerifiedTalmud.Catalog
/-! 103b:8. The flags say whether in the Temple and whether to draw blood. Forbidden everywhere. -/
namespace Talmud.ReedOnTheFinger
open Catalog

def words : List String := ["מתני׳", "כהן", "שלקה", "באצבעו", "כורך", "עליה", "גמי", "במקדש", "אבל", "לא", "במדינה", "אם", "להוציא", "דם", "כאן", "וכאן", "אסור:"]

abbrev permitted2914 (temple drawBlood : Bool) : Bool := temple && !drawBlood

theorem textualCase  :
    ((words.drop 1).take 7 = ["כהן", "שלקה", "באצבעו", "כורך", "עליה", "גמי", "במקדש"]) ∧
    (permitted2914 true false = true ∧ permitted2914 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["אם", "להוציא", "דם", "כאן", "וכאן", "אסור:"]) ∧
    (permitted2914 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedOnTheFinger
