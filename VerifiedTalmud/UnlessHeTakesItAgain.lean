import VerifiedTalmud.Catalog
/-! 115a:2. The flag says whether he took it again. They do not. -/
namespace Talmud.UnlessHeTakesItAgain
open Catalog

def words : List String := ["טעמא", "דהדר", "ומשכניה", "הא", "לא", "הדר", "ומשכניה", "לא"]

abbrev applies3471 (retook : Bool) : Bool := retook

theorem textualCase  :
    ((words.drop 0).take 3 = ["טעמא", "דהדר", "ומשכניה"]) ∧
    (applies3471 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["הא", "לא", "הדר", "ומשכניה", "לא"]) ∧
    (applies3471 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnlessHeTakesItAgain
