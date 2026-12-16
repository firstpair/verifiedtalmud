import VerifiedTalmud.Catalog
/-! 71a:21–22. The two entries refer to Rav Aha and Ravina in reporting order. Each possible assignment gives exactly one Torah position. The text leaves the assignment open. The second reading reverses the words for holy and it, then denies holiness to the products of the work. -/
namespace Talmud.UnassignedOpinionsOnShabbatProducts
open Catalog

def paragraph21 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מעשה", "שבת", "דאורייתא", "וחד", "אמר", "מעשה", "שבת", "דרבנן"]
def paragraph22 : List String := ["מ\"ד", "דאורייתא", "כדאמרן", "ומ\"ד", "דרבנן", "אמר", "קרא", "קדש", "הוא", "הוא", "קדש", "ואין", "מעשיו", "קדש"]

def words : List String := paragraph21 ++ paragraph22
abbrev torah115 (first : Bool) := (first,!first)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 5 = ["פליגי", "בה", "רב", "אחא", "ורבינא"] ∧
     (words.drop 5).take 10 = ["חד", "אמר", "מעשה", "שבת", "דאורייתא", "וחד", "אמר", "מעשה", "שבת", "דרבנן"]) ∧
    ((torah115 b).1 ≠ (torah115 b).2 ∧ torah115 b ≠ torah115 (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 22).take 7 = ["קדש", "הוא", "הוא", "קדש", "ואין", "מעשיו", "קדש"]) ∧
    ((paragraph22.drop 7).take 2 = ((paragraph22.drop 9).take 2).reverse ∧ paragraph22.drop 11 = ["ואין","מעשיו","קדש"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnassignedOpinionsOnShabbatProducts
