import VerifiedTalmud.Catalog
/-! 10b:1. End of the festival. As stipulated. -/
namespace Talmud.UntilEndOfFestival
open Catalog

def words : List String := ["עד", "מוצאי", "יום", "טוב", "האחרון", "של", "חג", "ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו", "דלמא", "מן", "הצד"]

abbrev condition4235 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["עד", "מוצאי", "יום", "טוב", "האחרון", "של", "חג"]) ∧
    (condition4235 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו"]) ∧
    (condition4235 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilEndOfFestival
