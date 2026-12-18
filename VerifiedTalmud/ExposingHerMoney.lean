import VerifiedTalmud.Catalog
/-! 51a:3. The flag says whether he meant to expose her money. He wanted to reveal her money. -/
namespace Talmud.ExposingHerMoney
open Catalog

def words : List String := ["הא", "ראיה", "יש", "לימא", "לגלויי", "זוזי", "הוא", "דבעי"]

abbrev valid2982 (exposure : Bool) : Bool := !exposure

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "ראיה", "יש"]) ∧
    (valid2982 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["לימא", "לגלויי", "זוזי", "הוא", "דבעי"]) ∧
    (valid2982 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExposingHerMoney
