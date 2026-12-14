import VerifiedTalmud.Catalog
/-! 23b:19–20. The flags mark that the other reading fits the mishna to everyone and that one’s own reading does. Rabbi Yoḥanan’s own reading fits everyone, so he has no reason to switch. The flags mark an inclusive prohibition and an item already forbidden. On an item already forbidden, only an inclusive prohibition takes effect. -/
namespace Talmud.WhyReishLakishDisagrees
open Catalog

def paragraph19 : List String := ["בשלמא", "רבי", "יוחנן", "לא", "אמר", "כריש", "לקיש", "דמוקים", "לה", "למתניתין", "כדברי", "הכל", "אלא", "ר\"ל", "מאי", "טעמא", "לא", "אמר", "כר'", "יוחנן"]
def paragraph20 : List String := ["אמר", "לך", "כי", "אמרינן", "איסור", "כולל"]

def words : List String := paragraph19 ++ paragraph20
abbrev reasonToSwitch (otherFitsAll ownFitsAll : Bool) := otherFitsAll && !ownFitsAll
abbrev takesEffect (inclusive alreadyForbidden : Bool) := !alreadyForbidden || inclusive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["בשלמא", "רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["כריש", "לקיש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 12 = ["בשלמא", "רבי", "יוחנן", "לא", "אמר", "כריש", "לקיש", "דמוקים", "לה", "למתניתין", "כדברי", "הכל"]) ∧
    (reasonToSwitch o true = false ∧ reasonToSwitch true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 6 = ["אמר", "לך", "כי", "אמרינן", "איסור", "כולל"]) ∧
    (takesEffect i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhyReishLakishDisagrees
