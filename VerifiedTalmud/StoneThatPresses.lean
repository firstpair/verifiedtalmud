import VerifiedTalmud.Catalog
/-! 55a:1. The flag says whether it is she herself. The Gemara asks. -/
namespace Talmud.StoneThatPresses
open Catalog

def words : List String := ["אי", "מה", "היא", "מטמאה", "באבן", "מסמא", "אף", "מדוה", "נמי", "מטמאה", "באבן", "מסמא"]

abbrev impure3294 (sourceItself : Bool) : Bool := sourceItself

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "מה", "היא", "מטמאה", "באבן", "מסמא"]) ∧
    (impure3294 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אף", "מדוה", "נמי", "מטמאה", "באבן", "מסמא"]) ∧
    (impure3294 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneThatPresses
