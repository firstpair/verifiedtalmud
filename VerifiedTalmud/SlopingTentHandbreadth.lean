import VerifiedTalmud.Catalog
/-! 102b:1. Condition. Like tents. -/
namespace Talmud.SlopingTentHandbreadth
open Catalog

def words : List String := ["בשיפועה", "טפח", "אבל", "יש", "בשיפועה", "טפח", "שיפועי", "אהלים", "כאהלים", "דמו"]

abbrev tent5259 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["בשיפועה", "טפח"]) ∧
    (tent5259 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["שיפועי", "אהלים", "כאהלים", "דמו"]) ∧
    (tent5259 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlopingTentHandbreadth
