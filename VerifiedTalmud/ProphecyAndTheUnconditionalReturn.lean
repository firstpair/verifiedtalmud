import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.ReturnTheMansWifeInAnyCase
/-! 9b:1. The challenge continues the response to Abaye at 9a:12. In the command to Abimelech compare the proposed condition of prophecy with an unconditional obligation to restore. The question raises a consequence rejected in 9b:2, where the words in any case follow the instruction to restore the man’s wife. -/
namespace Talmud.ProphecyAndTheUnconditionalReturn
open Catalog

def words : List String := ["אשת", "נביא", "הוא", "דתיהדר", "דלאו", "נביא", "לא", "תיהדר"]

abbrev answer1675 := Talmud.ReturnTheMansWifeInAnyCase.paragraph2
abbrev restore1675 (restrict prophet : Bool) := !restrict || prophet
def inPassage (p : Person) : Bool := [«abimelech-of-gerar»].contains p

theorem textualCase (p : Bool) :
    (inPassage «abimelech-of-gerar» = true ∧
     (words.drop 0).take 8 = ["אשת", "נביא", "הוא", "דתיהדר", "דלאו", "נביא", "לא", "תיהדר"]) ∧
    (restore1675 true p ≠ restore1675 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abimelech-of-gerar» = true ∧
     (words.drop 4).take 4 = ["דלאו", "נביא", "לא", "תיהדר"]) ∧
    ((answer1675.drop 23).take 4 = ["אשת","האיש","מכל","מקום"] ∧ restore1675 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProphecyAndTheUnconditionalReturn
