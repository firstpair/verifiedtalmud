import VerifiedTalmud.Catalog
/-! 46b:1. The flag says whether he has palms. The same law either way. -/
namespace Talmud.WithOrWithoutPalms
open Catalog

def words : List String := ["ומי", "מעכבא", "והתניא", "(במדבר", "ו,", "יג)", "זאת", "תורת", "הנזיר", "בין", "שיש", "לו", "כפים", "בין", "שאין", "לו", "כפים"]

abbrev bound3014 (palms : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומי", "מעכבא"]) ∧
    (bound3014 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["בין", "שיש", "לו", "כפים", "בין", "שאין", "לו", "כפים"]) ∧
    (bound3014 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithOrWithoutPalms
