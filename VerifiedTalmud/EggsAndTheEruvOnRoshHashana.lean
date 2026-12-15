import VerifiedTalmud.Catalog
/-! 6a:9. The first flag says the ruling follows Neharde’a, the second that the two days are those of Rosh HaShana. Neharde’a permits even an egg laid on the first day. He had said explicitly that he does not hold the Nehardean view, so on Rosh HaShana nothing is permitted on that basis. -/
namespace Talmud.EggsAndTheEruvOnRoshHashana
open Catalog

def words : List String := ["והא", "אמרי", "נהרדעי", "אף", "ביצה", "מותרת", "אמר", "ליה", "רב", "מרדכי", "בפירוש", "אמר", "לי", "מר", "דלא", "סבר", "להא", "דנהרדעי"]

abbrev permitted (followsNehardea twoDayRoshHashana : Bool) : Bool := followsNehardea || !twoDayRoshHashana

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 8).take 2 = ["רב", "מרדכי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     (words.drop 3).take 3 = ["אף", "ביצה", "מותרת"]) ∧
    (permitted true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-mordekhai» = true ∧
     (words.drop 14).take 4 = ["דלא", "סבר", "להא", "דנהרדעי"]) ∧
    (permitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggsAndTheEruvOnRoshHashana
