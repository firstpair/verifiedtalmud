import VerifiedTalmud.Catalog
/-! 37b:9. Food is graded 1 for twigs and 2 for beams. On Rav’s limit of 1, an animal that cannot stand counts as endangered even if it eats twigs; one that stands does not. His limit is 2: even an animal that eats beams counts, if it cannot stand. -/
namespace Talmud.EndangeredAnimalTwigsOrBeams
open Catalog

def words : List String := ["בסורא", "מתני", "הכי", "בפומבדיתא", "מתני", "הכי", "היכי", "דמיא", "מסוכנת", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "שמעמידין", "אותה", "ואינה", "עומדת", "ואפילו", "אוכלת", "בקעיות", "רמי", "בר", "יחזקאל", "אמר", "אפילו", "אוכלת", "קורות"]

abbrev endangered (stands : Bool) (food limit : Nat) : Bool := !stands && decide (food ≤ limit)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 22).take 3 = ["רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 14).take 8 = ["כל", "שמעמידין", "אותה", "ואינה", "עומדת", "ואפילו", "אוכלת", "בקעיות"]) ∧
    (endangered false 1 1 = true ∧ endangered false 2 1 = false ∧ endangered true 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 22).take 7 = ["רמי", "בר", "יחזקאל", "אמר", "אפילו", "אוכלת", "קורות"]) ∧
    (endangered false 2 2 = true ∧ endangered true 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EndangeredAnimalTwigsOrBeams
