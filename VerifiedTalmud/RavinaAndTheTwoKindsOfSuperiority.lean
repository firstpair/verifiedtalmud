import VerifiedTalmud.Catalog
/-! 94a:1–2. Order the two descriptions by possessing every attribute the other has. Prophecy alone and seeing alone are incomparable in this order. A description covering both initial advantages must have both attributes. Ravina’s subsequent account of fear does not change the distinction between the subjects’ own vision and prophecy. -/
namespace Talmud.RavinaAndTheTwoKindsOfSuperiority
open Catalog

def paragraph1 : List String := ["אינהו", "עדיפי", "מיניה", "ואיהו", "עדיף", "מנייהו", "אינהו", "עדיפי", "מיניה", "דאינהו", "נביאי", "ואיהו", "לאו", "נביא", "ואיהו", "עדיף", "מנייהו", "דאיהו", "חזא", "ואינהו", "לא", "חזו"]
def paragraph2 : List String := ["וכי", "מאחר", "דלא", "חזו", "מאי", "טעמא", "איבעות", "אע\"ג", "דאינהו", "לא", "חזו", "מידי", "מזלייהו", "חזי", "אמר", "רבינא", "ש\"מ", "האי", "מאן", "דמבעית", "אף", "על", "גב", "דאיהו", "לא", "חזי", "מזליה", "חזי"]

def words : List String := paragraph1 ++ paragraph2
def dominates (prophet saw prophetOther sawOther : Bool) := (!prophetOther || prophet) && (!sawOther || saw)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 37).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 5 = ["דאינהו", "נביאי", "ואיהו", "לאו", "נביא"] ∧
     (words.drop 17).take 5 = ["דאיהו", "חזא", "ואינהו", "לא", "חזו"]) ∧
    (dominates true false false true = false ∧ dominates false true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 6 = ["אינהו", "עדיפי", "מיניה", "ואיהו", "עדיף", "מנייהו"] ∧
     (words.drop 42).take 6 = ["אף", "על", "גב", "דאיהו", "לא", "חזי"]) ∧
    ((dominates p s true false = true ∧ dominates p s false true = true) ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.RavinaAndTheTwoKindsOfSuperiority
