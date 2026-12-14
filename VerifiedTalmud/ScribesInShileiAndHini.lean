import VerifiedTalmud.Catalog
/-! 116a:6–7. Places: 1 Shilei, 2 Hini. Rav and Rav Huna: write the place where the scribes are (here Shilei), even if the instructions were given in Hini. Rav Yeimar: no concern; Ravina: there is concern; the halakha is that there is concern. -/
namespace Talmud.ScribesInShileiAndHini
open Catalog

def paragraph6 : List String := ["כדאמר", "להו", "רב", "לספרי", "וכן", "אמר", "להו", "רב", "הונא", "לספרי", "כי", "איתנכו", "בשילי", "כתובו", "בשילי", "אע\"ג", "דמימסרן", "מילי", "בהיני", "וכי", "איתנכו", "בהיני", "כתובו", "בהיני", "אע\"ג", "דמימסרן", "מילי", "בשילי"]
def paragraph7 : List String := ["מאי", "הוה", "עלייהו", "דשומשמי", "רב", "יימר", "אמר", "לא", "חיישינן", "רבינא", "אמר", "חיישינן", "והלכתא", "חיישינן:"]

def words : List String := paragraph6 ++ paragraph7
abbrev validPlace (written present : Nat) : Bool := written == present
abbrev concerned (p : Person) : Bool := if p = «rav-yeimar» then false else if p = «ravina-(i)» then true else true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["כדאמר", "להו", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 3 = ["רב", "הונא", "לספרי"]) else
  if p = «rav-yeimar» then decide ((words.drop 32).take 3 = ["רב", "יימר", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 37).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 9 = ["כי", "איתנכו", "בשילי", "כתובו", "בשילי", "אע\"ג", "דמימסרן", "מילי", "בהיני"]) ∧
    (validPlace 1 1 = true ∧ validPlace 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 32).take 10 = ["רב", "יימר", "אמר", "לא", "חיישינן", "רבינא", "אמר", "חיישינן", "והלכתא", "חיישינן:"]) ∧
    (concerned «rav-yeimar» = false ∧ concerned «ravina-(i)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScribesInShileiAndHini
