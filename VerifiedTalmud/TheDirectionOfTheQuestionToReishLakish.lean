import VerifiedTalmud.Catalog
/-! 17a:13. Identify the opening subject and the comparison introduced by the prefixed kaf. Isolate the introductory reply and leave its reasoning to the next page. -/
namespace Talmud.TheDirectionOfTheQuestionToReishLakish
open Catalog

def words : List String := ["ריש", "לקיש", "מ\"ט", "לא", "אמר", "כרבי", "יוחנן", "אמר", "לך"]

abbrev challenged := words.take 2
abbrev compared := (words.drop 5).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["כרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["ריש", "לקיש", "מ\"ט", "לא", "אמר", "כרבי", "יוחנן"]) ∧
    (challenged = ["ריש","לקיש"] ∧ compared = ["כרבי","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 2 = ["אמר", "לך"]) ∧
    (words.drop 7 = ["אמר","לך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDirectionOfTheQuestionToReishLakish
