import VerifiedTalmud.Catalog
/-! 74a:11. Yes. Free for derivation. -/
namespace Talmud.FreeForDerivation
open Catalog

def words : List String := ["מופני", "דאי", "לא", "מופני", "איכא", "למיפרך", "מה", "לפסח", "שכן", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "לאיי", "אפנויי", "מופני"]

abbrev free3673 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מופני"]) ∧
    (free3673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 2 = ["אפנויי", "מופני"]) ∧
    (free3673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FreeForDerivation
