import VerifiedTalmud.Catalog
/-! 28a:1. The flag says whether it counts as the tail. It shifts the altar’s portion to man. -/
namespace Talmud.TailSkinLikeTheTail
open Catalog

def words : List String := ["כאליה", "דמי", "והא", "קא", "מחשב", "מאכילת", "מזבח", "לאדם"]

abbrev shiftsConsumption3126 (likeTail : Bool) : Bool := likeTail

theorem textualCase  :
    ((words.drop 0).take 2 = ["כאליה", "דמי"]) ∧
    (shiftsConsumption3126 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["והא", "קא", "מחשב", "מאכילת", "מזבח", "לאדם"]) ∧
    (shiftsConsumption3126 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TailSkinLikeTheTail
