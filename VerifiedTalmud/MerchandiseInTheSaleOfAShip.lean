import VerifiedTalmud.Catalog
/-! 77b:4. Apply Rav Pappa’s gloss of antikei to a plain ship sale. Compare the listed exclusions with and without the final clause, without classifying unlisted items. -/
namespace Talmud.MerchandiseInTheSaleOfAShip
open Catalog

def words : List String := ["אבל", "לא", "מכר", "לא", "את", "העבדים", "ולא", "את", "המרצופין", "ולא", "את", "האנתיקי", "וכו':", "מאי", "אנתיקי", "אמר", "רב", "פפא", "עיסקא", "דבגווה:"]

abbrev excludedFromShip (servant bag cargo : Bool) := servant || bag || cargo

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["ולא", "את", "האנתיקי", "וכו':"] ∧
     (words.drop 13).take 7 = ["מאי", "אנתיקי", "אמר", "רב", "פפא", "עיסקא", "דבגווה:"]) ∧
    (excludedFromShip false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s b c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 9 = ["לא", "את", "העבדים", "ולא", "את", "המרצופין", "ולא", "את", "האנתיקי"]) ∧
    (excludedFromShip s b c ≠ (s || b) ↔ s = false ∧ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases c <;> decide

end Talmud.MerchandiseInTheSaleOfAShip
