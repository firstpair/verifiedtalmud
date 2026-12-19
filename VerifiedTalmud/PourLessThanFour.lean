import VerifiedTalmud.Catalog
/-! 88b:1. Pours. The flag says whether a pit. -/
namespace Talmud.PourLessThanFour
open Catalog

def words : List String := ["פחות", "מד'", "שופכן", "אי", "דעביד", "עוקה", "שרי", "אי", "לא", "אסור"]

abbrev permitted5279 (pit : Bool) : Bool := pit

theorem textualCase  :
    ((words.drop 0).take 3 = ["פחות", "מד'", "שופכן"]) ∧
    (permitted5279 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["אי", "דעביד", "עוקה", "שרי", "אי", "לא", "אסור"]) ∧
    (permitted5279 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PourLessThanFour
