import VerifiedTalmud.Catalog
/-! 81a:3. Pappa restricts the grazing concession to small animals among mature trees. The growth flag distinguishes the two kinds of woodland. The explicit exclusion for large animals among mature trees and the stronger exclusion for young growth cover both cases. -/
namespace Talmud.PappasFourGrazingCases
open Catalog

def words : List String := ["שיהו", "מרעין", "בחורשין", "אמר", "רב", "פפא", "לא", "אמרן", "אלא", "דקה", "בגסה", "אבל", "דקה", "בדקה", "וגסה", "בגסה", "לא", "וכל", "שכן", "גסה", "בדקה", "דלא:"]

abbrev grazing (largeAnimal matureTrees : Bool) := !largeAnimal && matureTrees

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 5 = ["לא", "אמרן", "אלא", "דקה", "בגסה"] ∧
     (words.drop 12).take 5 = ["דקה", "בדקה", "וגסה", "בגסה", "לא"]) ∧
    (grazing false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 5 = ["וכל", "שכן", "גסה", "בדקה", "דלא:"]) ∧
    (grazing true g = false ∧ grazing g g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PappasFourGrazingCases
