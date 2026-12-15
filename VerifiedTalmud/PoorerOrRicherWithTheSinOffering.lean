import VerifiedTalmud.Catalog
/-! 27b:16–17. Levels: 2 a lamb or goat, 1 a bird, 0 a tenth of an ephah; the first input is what the money was designated for, the second his present means. The offering follows his present means. The first flag marks a bird, the second a blemish. A blemished lamb or goat is redeemed and its money used, but a bird has no redemption. -/
namespace Talmud.PoorerOrRicherWithTheSinOffering
open Catalog

def paragraph16 : List String := ["כיצד", "הפריש", "לכשבה", "ולשעירה", "והעני", "יביא", "עוף", "העני", "יביא", "עשירית", "האיפה", "הפריש", "עשירית", "האיפה", "והעשיר", "יביא", "עוף", "העשיר", "יביא", "כשבה", "או", "שעירה"]
def paragraph17 : List String := ["הפריש", "כשבה", "או", "שעירה", "ונסתאבו", "יביא", "בדמיהן", "עוף", "הפריש", "עוף", "ונסתאב", "לא", "יביא", "בדמיו", "עשירית", "האיפה", "שאין", "לעוף", "פדיון"]

def words : List String := paragraph16 ++ paragraph17
abbrev offeringFor (designated wealth : Nat) : Nat := wealth
abbrev canRedeem (isBird blemished : Bool) : Bool := blemished && !isBird

theorem textualCase  :
    ((words.drop 4).take 7 = ["והעני", "יביא", "עוף", "העני", "יביא", "עשירית", "האיפה"]) ∧
    (offeringFor 2 1 = 1 ∧ offeringFor 2 0 = 0 ∧ offeringFor 0 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 38).take 3 = ["שאין", "לעוף", "פדיון"]) ∧
    (canRedeem true b = false ∧ canRedeem false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PoorerOrRicherWithTheSinOffering
