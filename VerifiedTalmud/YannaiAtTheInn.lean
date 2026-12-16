import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:19. The narrative distinguishes the scorpions in the sample from the later transformation of the innkeeper. Within the story her companion reverses the transformation after the drink. -/
namespace Talmud.YannaiAtTheInn
open Catalog

def words : List String := ["ינאי", "איקלע", "לההוא", "אושפיזא", "אמר", "להו", "אשקין", "מיא", "קריבו", "שתיתא", "חזא", "דקא", "מרחשן", "שפוותה", "שדא", "פורתא", "מיניה", "הוו", "עקרבי", "אמר", "להו", "אנא", "שתאי", "מדידכו", "אתון", "נמי", "שתו", "מדידי", "אשקייה", "הואי", "חמרא", "רכבה", "סליק", "לשוקא", "אתא", "חברתה", "פשרה", "לה", "חזייה", "דרכיב", "וקאי", "אאיתתא", "בשוקא"]

abbrev sample180 (cast : Bool) := if cast then "scorpions" else "drink"
abbrev appearance180 (drank released : Bool) := if drank && !released then "donkey" else "woman"

def inPassage (p : Person) : Bool :=
  if p = «yannai-at-the-inn» then decide ((words.drop 0).take 1 = ["ינאי"]) else
  false

theorem textualCase  :
    (inPassage «yannai-at-the-inn» = true ∧
     (words.drop 14).take 5 = ["שדא", "פורתא", "מיניה", "הוו", "עקרבי"]) ∧
    (sample180 false = "drink" ∧ sample180 true = "scorpions" ∧ sample180 true ≠ appearance180 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «yannai-at-the-inn» = true ∧
     (words.drop 28).take 3 = ["אשקייה", "הואי", "חמרא"] ∧
     (words.drop 34).take 4 = ["אתא", "חברתה", "פשרה", "לה"]) ∧
    (appearance180 true r = "woman" ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.YannaiAtTheInn
