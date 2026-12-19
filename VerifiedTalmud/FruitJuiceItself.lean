import VerifiedTalmud.Catalog
/-! 75a:1. The flag says whether the fruit juice is present. It is absent. -/
namespace Talmud.FruitJuiceItself
open Catalog

def words : List String := ["לקיוהא", "דפירא", "בעיניה", "הכא", "ליתא", "לקיוהא", "דפירא", "בעיניה:"]

abbrev forbidden3688 (juiceItself : Bool) : Bool := juiceItself

theorem textualCase  :
    ((words.drop 0).take 3 = ["לקיוהא", "דפירא", "בעיניה"]) ∧
    (forbidden3688 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["הכא", "ליתא", "לקיוהא", "דפירא", "בעיניה:"]) ∧
    (forbidden3688 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitJuiceItself
