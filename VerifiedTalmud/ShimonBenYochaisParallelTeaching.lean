import VerifiedTalmud.Catalog
/-! 60b:20. The introductory וכן precedes the name. The claim begins on the following side. Model the scope argument of Yevamot 61a:1 for tent impurity alone, holding other conditions fixed. -/
namespace Talmud.ShimonBenYochaisParallelTeaching
open Catalog

def words : List String := ["תניא", "וכן", "היה", "ר\"ש", "בן", "יוחאי", "אומר"]

abbrev teacher := «shimon-bar-yochai»
abbrev applies (inScope sharedTent : Bool) := inScope && sharedTent

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["ר\"ש", "בן", "יוחאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["תניא", "וכן", "היה", "ר\"ש", "בן", "יוחאי", "אומר"]) ∧
    (teacher = «shimon-bar-yochai» ∧ words.take 2 = ["תניא","וכן"] ∧ words.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["ר\"ש", "בן", "יוחאי", "אומר"]) ∧
    (applies true t ≠ applies false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShimonBenYochaisParallelTeaching
