import VerifiedTalmud.Catalog
/-! 68b:13–14. The flags mark pinching by a non-priest, killing with a knife, and Rav’s view. For Rabbi Yohanan a non-priest’s pinching does not make the bird a carcass; a knife does. For Rav a non-priest’s pinching already renders the bird a carcass, so “all” cannot come to add him. -/
namespace Talmud.NonPriestPinchingAndTheThroat
open Catalog

def paragraph13 : List String := ["ורבי", "יוחנן", "אמר", "זר", "אין", "מטמא", "אבית", "הבליעה", "סכין", "מטמא", "אבית", "הבליעה"]
def paragraph14 : List String := ["תנן", "כל", "הפסולין", "שמלקו", "מליקתן", "פסולה", "בשלמא", "לר'", "יוחנן", "כל", "לאיתויי", "זר", "אלא", "לרב", "כל", "לאיתויי", "מאי"]

def words : List String := paragraph13 ++ paragraph14
abbrev carcass (nonPriest knife ravView : Bool) := knife || (nonPriest && ravView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["ורבי", "יוחנן", "אמר", "זר"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["אלא", "לרב", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 9 = ["זר", "אין", "מטמא", "אבית", "הבליעה", "סכין", "מטמא", "אבית", "הבליעה"]) ∧
    (carcass true false false = false ∧ carcass false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 5 = ["אלא", "לרב", "כל", "לאיתויי", "מאי"]) ∧
    (carcass true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonPriestPinchingAndTheThroat
