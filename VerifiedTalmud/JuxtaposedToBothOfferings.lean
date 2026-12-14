import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:6–7. Ravina: otherwise one might think a law learned by juxtaposition teaches again by juxtaposition, since the sin offering learns the north from the burnt offering. The flags mark a law learned by juxtaposition and its teaching by juxtaposition; consecrated matters do not allow both. Let the verse juxtapose the guilt offering to the burnt offering alone: two juxtapositions appear where one would do. -/
namespace Talmud.JuxtaposedToBothOfferings
open Catalog

def paragraph6 : List String := ["אמר", "רבינא", "איצטריך", "אי", "אקשיה", "לחטאת", "ולא", "אקשיה", "לעולה", "הוה", "אמינא", "חטאת", "מהיכן", "למדה", "מעולה", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]
def paragraph7 : List String := ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "וניקשיה", "לעולה", "ולא", "ניקשיה", "לחטאת"]

def words : List String := paragraph6 ++ paragraph7
abbrev teachesAgain (learnedByHekesh teachesByHekesh : Bool) := !(learnedByHekesh && teachesByHekesh)
abbrev juxtapositions (toSinOffering toBurntOffering : Nat) : Nat := toSinOffering + toBurntOffering

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["אמר", "רבינא", "איצטריך"]) else
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 21).take 6 = ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 15).take 6 = ["דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]) ∧
    (teachesAgain true t = !t ∧ teachesAgain false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 28).take 5 = ["וניקשיה", "לעולה", "ולא", "ניקשיה", "לחטאת"]) ∧
    (juxtapositions 1 1 = 2 ∧ juxtapositions 0 1 = 1 ∧ juxtapositions a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold juxtapositions
  omega

end Talmud.JuxtaposedToBothOfferings
