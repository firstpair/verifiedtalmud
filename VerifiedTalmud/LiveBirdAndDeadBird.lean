import VerifiedTalmud.Catalog
/-! 102b:1. The first flag marks a kosher species, the second a bird eaten alive; the value 0 means any amount and 1 an olive-bulk. Eaten alive, any amount; dead and unslaughtered, an olive-bulk. The flags and values are as before. Whether alive or dead, any amount. -/
namespace Talmud.LiveBirdAndDeadBird
open Catalog

def words : List String := ["אכל", "צפור", "טהורה", "בחייה", "בכל", "שהוא", "במיתתה", "בכזית", "וטמאה", "בין", "בחייה", "בין", "במיתתה", "בכל", "שהוא", "הכא", "נמי", "במשהו", "בשר", "גידים", "ועצמות"]

abbrev minimumForLashes (kosher alive : Bool) : Nat := if kosher && !alive then 1 else 0

theorem textualCase  :
    ((words.drop 0).take 8 = ["אכל", "צפור", "טהורה", "בחייה", "בכל", "שהוא", "במיתתה", "בכזית"]) ∧
    (minimumForLashes true true = 0 ∧ minimumForLashes true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 8).take 7 = ["וטמאה", "בין", "בחייה", "בין", "במיתתה", "בכל", "שהוא"]) ∧
    (minimumForLashes false a = 0) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LiveBirdAndDeadBird
