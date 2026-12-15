import VerifiedTalmud.Catalog
/-! 7b:9. Read the final abbreviation as Rav said, following the aligned edition. Order the pair as reporter and source. Only the abbreviation remains after the reporter’s name. The question itself begins on 8a. -/
namespace Talmud.GiddelTransmitsTheQuestionOfAnOath
open Catalog

def words : List String := ["ואמר", "רב", "גידל", "א''ר"]

abbrev reported := («rav-giddel»,«rav»)
abbrev formula := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["א''ר"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["ואמר", "רב", "גידל", "א''ר"]) ∧
    (reported.1 = «rav-giddel» ∧ reported.2 = «rav» ∧ reported.1 ≠ reported.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 1 = ["א''ר"]) ∧
    (formula = ["א''ר"] ∧ formula.drop 1 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiddelTransmitsTheQuestionOfAnOath
