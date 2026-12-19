import VerifiedTalmud.Catalog
/-! 42a:1. There would be a rumor. It miscarried. -/
namespace Talmud.PerhapsItMiscarried
open Catalog

def words : List String := ["מהו", "דתימא", "אם", "איתא", "דילדה", "קלא", "הוה", "ליה", "קא", "משמע", "לן", "אימר", "אפולי", "אפיל:"]

abbrev miscarried4105 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["אם", "איתא", "דילדה", "קלא", "הוה", "ליה"]) ∧
    (miscarried4105 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["קא", "משמע", "לן", "אימר", "אפולי", "אפיל:"]) ∧
    (miscarried4105 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerhapsItMiscarried
