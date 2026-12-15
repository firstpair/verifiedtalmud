import VerifiedTalmud.Catalog
/-! 66b:1. Compare the two imperative phrases, excluding the intervening attribution. Read the first verb as seizing the opportunity and the second as pronouncing the blessing. -/
namespace Talmud.RepeatedAdviceToLeadTheBlessing
open Catalog

def words : List String := ["חטוף", "ובריך", "וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "חטוף", "ובריך"]

abbrev firstAdvice := words.take 2
abbrev paternalAdvice := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 6).take 2 = ["לרבה", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 10 = ["חטוף", "ובריך", "וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "חטוף", "ובריך"]) ∧
    (firstAdvice = paternalAdvice) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 2).take 8 = ["וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "חטוף", "ובריך"]) ∧
    (paternalAdvice = ["חטוף","ובריך"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedAdviceToLeadTheBlessing
