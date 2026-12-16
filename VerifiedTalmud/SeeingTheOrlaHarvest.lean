import VerifiedTalmud.Catalog
/-! 36b:1. In the uncertain orla case outside the land on 36a, purchase is possible if the buyer does not witness picking. Compare only the land itself and abroad beyond Syria. The purchaser may not see the owner pick the fruit. -/
namespace Talmud.SeeingTheOrlaHarvest
open Catalog

def words : List String := ["ולוקח", "ובלבד", "שלא", "יראנו", "לוקט"]

abbrev mayBuy549 (abroad seen : Bool) := abroad && !seen

theorem textualCase (a : Bool) :
    ((words.drop 0).take 1 = ["ולוקח"]) ∧
    (mayBuy549 a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 1).take 4 = ["ובלבד", "שלא", "יראנו", "לוקט"]) ∧
    (mayBuy549 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeeingTheOrlaHarvest
