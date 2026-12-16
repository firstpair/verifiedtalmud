import VerifiedTalmud.Catalog
/-! 28b:4. The promise is placed in the future. Absence of a claim in this model makes no assertion about present circumstances. The two clauses pair an end to death with the wiping of tears from every face. -/
namespace Talmud.TheConsolationAtTheCloseOfTheMishna
open Catalog

def words : List String := ["אבל", "לעתיד", "לבא", "הוא", "אומר", "(ישעיהו", "כה,", "ח)", "בלע", "המות", "לנצח", "ומחה", "ה'", "אלהים", "דמעה", "מעל", "כל", "פנים", "וגו':"]

abbrev promise442 (futureStage : Bool) := if futureStage then some ("death ended","tears wiped") else none

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 5).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["אבל", "לעתיד", "לבא", "הוא", "אומר"] ∧
     (words.drop 8).take 3 = ["בלע", "המות", "לנצח"]) ∧
    ((promise442 f).isSome = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 11).take 7 = ["ומחה", "ה'", "אלהים", "דמעה", "מעל", "כל", "פנים"]) ∧
    (promise442 true = some ("death ended","tears wiped")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConsolationAtTheCloseOfTheMishna
