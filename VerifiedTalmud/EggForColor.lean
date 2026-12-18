import VerifiedTalmud.Catalog
/-! 140a:1. The flag says whether the egg is used only for its color. Only for color. -/
namespace Talmud.EggForColor
open Catalog

def words : List String := ["לפי", "שאין", "עושין", "אותה", "אלא", "לגוון"]

abbrev selecting2573 (forColor : Bool) : Bool := !forColor

theorem textualCase  :
    ((words.drop 0).take 4 = ["לפי", "שאין", "עושין", "אותה"]) ∧
    (selecting2573 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["אלא", "לגוון"]) ∧
    (selecting2573 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggForColor
