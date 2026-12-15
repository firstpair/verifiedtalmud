import VerifiedTalmud.Catalog
/-! 39b:16. Use the order of the three narrative verbs without drawing a causal conclusion about the reported events. Check the transition to the next day and the final word two. The continuation of the reply is outside this paragraph. -/
namespace Talmud.SequenceOfTheBathhouseAccount
open Catalog

def words : List String := ["כי", "הא", "דרבי", "חנינא", "בר", "פפי", "תבעתיה", "ההיא", "מטרוניתא", "אמר", "מלתא", "ומלי", "נפשיה", "שיחנא", "וכיבא", "עבדה", "היא", "מילתא", "ואיתסי", "ערק", "טשא", "בההוא", "בי", "בני", "דכי", "הוו", "עיילין", "בתרין", "אפילו", "ביממא", "הוו", "מיתזקי", "למחר", "אמרו", "ליה", "רבנן", "מאן", "נטרך", "אמר", "להו", "שני"]

abbrev recoveryAndFlight := (words.drop 18).take 3
abbrev aftermath := words.drop 32

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa1» then decide ((words.drop 2).take 4 = ["דרבי", "חנינא", "בר", "פפי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa1» = true ∧
     (words.drop 0).take 6 = ["כי", "הא", "דרבי", "חנינא", "בר", "פפי"] ∧
     (words.drop 18).take 3 = ["ואיתסי", "ערק", "טשא"]) ∧
    (recoveryAndFlight = ["ואיתסי","ערק","טשא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa1» = true ∧
     (words.drop 32).take 6 = ["למחר", "אמרו", "ליה", "רבנן", "מאן", "נטרך"] ∧
     (words.drop 38).take 3 = ["אמר", "להו", "שני"]) ∧
    (aftermath.take 6 = ["למחר","אמרו","ליה","רבנן","מאן","נטרך"] ∧ aftermath.drop 6 = ["אמר","להו","שני"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SequenceOfTheBathhouseAccount
