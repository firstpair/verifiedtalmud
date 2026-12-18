import VerifiedTalmud.Catalog
/-! 22b:1. The flag says whether the matter is an egg laid on the first day of Rosh HaShana. For it the two days count as distinct. -/
namespace Talmud.NotSoWithAnEgg
open Catalog

def words : List String := ["מה", "שאין", "כן", "בביצה"]

abbrev secondDayDistinct2494 (egg : Bool) : Bool := !egg

theorem textualCase  :
    ((words.drop 0).take 3 = ["מה", "שאין", "כן"]) ∧
    (secondDayDistinct2494 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["בביצה"]) ∧
    (secondDayDistinct2494 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotSoWithAnEgg
