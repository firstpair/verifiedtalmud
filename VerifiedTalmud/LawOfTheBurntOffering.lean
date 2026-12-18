import VerifiedTalmud.Catalog
/-! 49a:1. The flag says whether the item went up on the altar. Yes. -/
namespace Talmud.LawOfTheBurntOffering
open Catalog

def words : List String := ["תנא", "אזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה"]

abbrev descends2857 (onAltar : Bool) : Bool := !onAltar

theorem textualCase  :
    ((words.drop 0).take 5 = ["תנא", "אזאת", "תורת", "העולה", "ריבה"]) ∧
    (descends2857 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["סמיך", "ליה"]) ∧
    (descends2857 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LawOfTheBurntOffering
