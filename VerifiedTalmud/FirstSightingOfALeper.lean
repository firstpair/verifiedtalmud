import VerifiedTalmud.Catalog
/-! 34b:17–18. The first flag says it is the first sighting of ziva, the second that the man is a leper. A first sighting of an ordinary man does not defile by carrying; the question is whether a leper’s does. From “his issue is unclean” the baraita teaches that the issue defiles by carrying, which Rava applies to the first sighting of a leper. The list gives the asker and the answerer. -/
namespace Talmud.FirstSightingOfALeper
open Catalog

def paragraph17 : List String := ["בעי", "רב", "יוסף", "ראייה", "ראשונה", "של", "מצורע", "מהו", "שתטמא", "במשא", "מקום", "זיבה", "מעין", "הוא", "ומטמא", "או", "דילמא", "לאו", "מעין", "הוא"]
def paragraph18 : List String := ["אמר", "רבא", "ת\"ש", "(ויקרא", "טו,", "ב)", "זובו", "טמא", "הוא", "לימד", "על", "הזוב", "שהוא", "טמא", "במאי", "אילימא", "בזב", "גרידא"]

def words : List String := paragraph17 ++ paragraph18
abbrev defilesByCarrying (firstSighting leper : Bool) : Bool := !firstSighting || leper
abbrev raisedThenAnswered : List Person := [«rav-yosef-b-chiyya», «rava»]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["בעי", "רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["ראייה", "ראשונה", "של", "מצורע", "מהו", "שתטמא", "במשא"]) ∧
    (defilesByCarrying true false = false ∧ defilesByCarrying false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 5 = ["לימד", "על", "הזוב", "שהוא", "טמא"]) ∧
    (defilesByCarrying true true = true ∧ raisedThenAnswered = [«rav-yosef-b-chiyya», «rava»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstSightingOfALeper
