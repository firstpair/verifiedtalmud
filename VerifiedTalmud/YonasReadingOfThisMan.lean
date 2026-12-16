import VerifiedTalmud.Catalog
/-! 22a:8. The first demonstrative closes the citation and the second introduces the exclusion of the levirate husband. Take direct to mean that the underlying husband test has been met before applying the exclusion. Hold the other conditions of the slander passage fixed. -/
namespace Talmud.YonasReadingOfThisMan
open Catalog

def words : List String := ["מיבעי", "ליה", "לכדתני", "ר'", "יונה", "דתני", "ר'", "יונה", "את", "בתי", "נתתי", "לאיש", "הזה", "הזה", "ולא", "ליבם"]

abbrev husbands172 (direct levirate : Bool) := direct && !levirate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 4).take 1 = ["יונה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 5).take 11 = ["דתני", "ר'", "יונה", "את", "בתי", "נתתי", "לאיש", "הזה", "הזה", "ולא", "ליבם"]) ∧
    (words.drop (words.length - 4) = ["הזה","הזה","ולא","ליבם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d l : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 13).take 3 = ["הזה", "ולא", "ליבם"]) ∧
    (husbands172 d l ≠ d ↔ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.YonasReadingOfThisMan
