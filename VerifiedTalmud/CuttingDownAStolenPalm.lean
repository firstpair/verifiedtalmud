import VerifiedTalmud.Catalog
/-! 96a:8–9. Names are numbered: 0 palm, 1 logs, 2 beams, 3 chips. Rav Pappa rules that a felled palm is still called a palm, so no change of name and no acquisition. Logs made into beams take a new name and are acquired; large beams cut into small beams are still beams and are not, while beams chopped into chips are. -/
namespace Talmud.CuttingDownAStolenPalm
open Catalog

def paragraph8 : List String := ["אמר", "רב", "פפא", "האי", "מאן", "דגזל", "דיקלא", "מחבריה", "וקטליה", "אע\"ג", "דשדיא", "מארעא", "לארעא", "דידיה", "לא", "קני", "מאי", "טעמא", "מעיקרא", "דיקלא", "מיקרי", "והשתא", "נמי", "דיקלא", "מיקרי", "דיקלא", "ועביד", "גובי", "לא", "קני", "השתא", "מיהת", "גובי", "דדיקלא", "מיקרי"]
def paragraph9 : List String := ["גובי", "ועבדינהו", "כשורי", "קני", "כשורי", "רברבי", "ועבדינהו", "כשורי", "זוטרי", "לא", "קני", "עבדינהו", "קצוצייתא", "קני"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquires (nameBefore nameAfter : Nat) : Bool := nameBefore != nameAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 7 = ["מעיקרא", "דיקלא", "מיקרי", "והשתא", "נמי", "דיקלא", "מיקרי"]) ∧
    (acquires 0 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 35).take 4 = ["גובי", "ועבדינהו", "כשורי", "קני"]) ∧
    (acquires 1 2 = true ∧ acquires 2 2 = false ∧ acquires 2 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CuttingDownAStolenPalm
