import VerifiedTalmud.Catalog
/-! 44b:1. Like substance. Liable. -/
namespace Talmud.TasteLikeSubstance
open Catalog

def words : List String := ["ליתן", "טעם", "כעיקר", "שאם", "שרה", "ענבים", "במים", "ויש", "בהן", "טעם", "יין", "חייב"]

abbrev liable4402 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ליתן", "טעם", "כעיקר"]) ∧
    (liable4402 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["ויש", "בהן", "טעם", "יין", "חייב"]) ∧
    (liable4402 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TasteLikeSubstance
