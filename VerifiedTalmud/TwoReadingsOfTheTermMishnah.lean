import VerifiedTalmud.Catalog
/-! 49a:14. Compare Rabbi Meir’s halakhot with Rabbi Yehuda’s midrash as answers to this question. The challenge relies on both proposed meanings differing from the written text itself. -/
namespace Talmud.TwoReadingsOfTheTermMishnah
open Catalog

def words : List String := ["מיתיבי", "איזו", "היא", "משנה", "ר'", "מאיר", "אומר", "הלכות", "ר'", "יהודה", "אומר", "מדרש"]

inductive Content where | law | exposition | scripture deriving DecidableEq
open Content
abbrev meaning (meir : Bool) := if meir then law else exposition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 11 = ["איזו", "היא", "משנה", "ר'", "מאיר", "אומר", "הלכות", "ר'", "יהודה", "אומר", "מדרש"]) ∧
    (meaning m = law ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["ר'", "יהודה", "אומר", "מדרש"]) ∧
    (meaning m ≠ scripture ∧ meaning m ≠ meaning (!m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoReadingsOfTheTermMishnah
