import VerifiedTalmud.Catalog
import VerifiedTalmud.IssisConcessionAtFridayTwilight
/-! 32b:1. Join the attribution from the checked end of 32a to this opening. The alternative inserts Shabbat before the shared bride and queen titles. The invitation in the plural belongs to the preceding report. Yannai addresses the bride twice in the singular. -/
namespace Talmud.GreetingTheBrideAtTwilight
open Catalog

def words : List String := ["בואו", "ונצא", "לקראת", "כלה", "מלכתא", "ואמרי", "לה", "לקראת", "שבת", "כלה", "מלכתא", "רבי", "ינאי", "מתעטף", "וקאי", "ואמר", "בואי", "כלה", "בואי", "כלה:"]

abbrev speaker := «rabbi-yannai»
abbrev joined := Talmud.IssisConcessionAtFridayTwilight.paragraph22 ++ words
abbrev firstGreeting := (words.drop 2).take 3
abbrev secondGreeting := (words.drop 7).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 11).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["בואו", "ונצא", "לקראת", "כלה", "מלכתא"] ∧
     (words.drop 5).take 6 = ["ואמרי", "לה", "לקראת", "שבת", "כלה", "מלכתא"]) ∧
    ((joined.drop 4).take 3 = ["חנינא","בואו","ונצא"] ∧ firstGreeting = secondGreeting.erase "שבת" ∧ secondGreeting.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 9 = ["רבי", "ינאי", "מתעטף", "וקאי", "ואמר", "בואי", "כלה", "בואי", "כלה:"]) ∧
    (speaker = «rabbi-yannai» ∧ words.count "בואי" = 2 ∧ words.count "בואו" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreetingTheBrideAtTwilight
