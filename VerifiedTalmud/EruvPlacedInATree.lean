import VerifiedTalmud.Catalog
/-! 33a:4–5. The flag selects Rabbi’s view; the height is in handbreadths. Height in handbreadths; the flags mark a basket hung on the tree and Rabbi’s view. -/
namespace Talmud.EruvPlacedInATree
open Catalog

def paragraph4 : List String := ["מאי", "רבי", "ומאי", "רבנן"]
def paragraph5 : List String := ["דתניא", "נתנו", "באילן", "למעלה", "מעשרה", "טפחים", "אין", "עירובו", "עירוב", "למטה", "מעשרה", "טפחים", "עירובו", "עירוב", "ואסור", "ליטלו", "בתוך", "שלשה", "מותר", "ליטלו", "נתנו", "בכלכלה", "ותלאו", "באילן", "אפילו", "למעלה", "מעשרה", "טפחים", "עירובו", "עירוב", "דברי", "רבי", "וחכמים", "אומרים", "כל", "מקום", "שאסור", "ליטלו", "אין", "עירובו", "עירוב"]

def words : List String := paragraph4 ++ paragraph5
abbrev validEruv (height : Nat) (basket rabbi : Bool) : Bool := decide (height < 10) || (basket && rabbi)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["מאי", "רבי", "ומאי", "רבנן"]) ∧
    (validEruv 11 true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 8 = ["נתנו", "באילן", "למעלה", "מעשרה", "טפחים", "אין", "עירובו", "עירוב"]) ∧
    (validEruv 9 false false = true ∧ validEruv 11 false true = false ∧ validEruv 11 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EruvPlacedInATree
