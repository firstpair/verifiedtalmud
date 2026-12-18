import VerifiedTalmud.Catalog
import VerifiedTalmud.LambsAndBurntOfferingAsExamples
/-! 34a:18. Pappa introduces Yose the Galilean’s teaching. Import the two tests in the continuation on Sanhedrin 34b and assume a common judgment of fitness. The first words of the quotation lead into the altar passage on the next folio. Vary the suitability inputs separately as a sensitivity test. -/
namespace Talmud.PappaIntroducesTheTwoExamples
open Catalog

def words : List String := ["אלא", "אמר", "רב", "פפא", "כדתניא", "ר'", "יוסי", "הגלילי", "אומר", "מתוך", "שנאמר"]

abbrev speakers1266 := («rav-pappa»,«rabbi-yose-hagelili»)
abbrev first1266 := Talmud.LambsAndBurntOfferingAsExamples.lambs
abbrev second1266 := Talmud.LambsAndBurntOfferingAsExamples.burnt

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 9 = ["אלא", "אמר", "רב", "פפא", "כדתניא", "ר'", "יוסי", "הגלילי", "אומר"]) ∧
    (first1266 t f = second1266 t f ∧ speakers1266.2 = «rabbi-yose-hagelili») := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (t a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 2 = ["מתוך", "שנאמר"]) ∧
    (first1266 t a ≠ second1266 t b ↔ t = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases b <;> decide

end Talmud.PappaIntroducesTheTwoExamples
