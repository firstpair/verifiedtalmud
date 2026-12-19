import VerifiedTalmud.Catalog
/-! 56a:1. Yes. Leaning. -/
namespace Talmud.IdolatryGoatsLeaning
open Catalog

def words : List String := ["לרבות", "שעירי", "עבודת", "כוכבים", "לסמיכה"]

abbrev leaning5363 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לרבות"]) ∧
    (leaning5363 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["שעירי", "עבודת", "כוכבים", "לסמיכה"]) ∧
    (leaning5363 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatryGoatsLeaning
