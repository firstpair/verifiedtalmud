import VerifiedTalmud.Catalog
/-! 6b:8. First flag: the testimony is disjointed; second: it is a capital case. Then it should save the accused from death. First flag: the mishna says he and they are killed; second: the accused and the witnesses are rendered plotting together. The mishna has them killed together, against the inference; the Gemara leaves it a difficulty. -/
namespace Talmud.DisjointedTestimonyInCapitalCases
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "זוטרא", "אלא", "מעתה", "בדיני", "נפשות", "תציל", "אלמה", "תנן", "הוא", "והן", "נהרגין", "קשיא:"]

abbrev saves (disjointed capital : Bool) : Bool := disjointed && capital
abbrev executed (heAndThey : Bool) (plotting : Bool) : Bool := heAndThey && plotting

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra1» then decide ((words.drop 2).take 2 = ["רב", "זוטרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zutra1» = true ∧
     (words.drop 4).take 5 = ["אלא", "מעתה", "בדיני", "נפשות", "תציל"]) ∧
    (saves true true = true ∧ saves false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zutra1» = true ∧
     (words.drop 9).take 5 = ["אלמה", "תנן", "הוא", "והן", "נהרגין"]) ∧
    (executed true true = true ∧ saves true true = true ∧ executed false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DisjointedTestimonyInCapitalCases
