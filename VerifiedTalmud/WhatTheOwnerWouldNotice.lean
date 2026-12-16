import VerifiedTalmud.Catalog
/-! 118b:18. Read the homecoming animals as noticed and the remote herd as unnoticed. Compare the example’s verdict with the general test of owner awareness. The generalization makes awareness decisive. A reversal changes the verdict predicted for either example. -/
namespace Talmud.WhatTheOwnerWouldNotice
open Catalog

def words : List String := ["ר\"י", "אומר", "בייתות", "לוקחין", "מהן", "מדבריות", "אין", "לוקחין", "מהן", "כללו", "של", "דבר", "כל", "שהרועה", "מוכר", "ובעל", "הבית", "מרגיש", "בו", "לוקחין", "מהן", "אין", "מרגיש", "בו", "אין", "לוקחין", "מהן"]

abbrev purchase110 (notices : Bool) := notices
abbrev examples110 (domestic : Bool) := if domestic then true else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 1 = ["ר\"י"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 7 = ["בייתות", "לוקחין", "מהן", "מדבריות", "אין", "לוקחין", "מהן"] ∧
     (words.drop 15).take 6 = ["ובעל", "הבית", "מרגיש", "בו", "לוקחין", "מהן"]) ∧
    (purchase110 n = examples110 d ↔ n = d) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 15 = ["כל", "שהרועה", "מוכר", "ובעל", "הבית", "מרגיש", "בו", "לוקחין", "מהן", "אין", "מרגיש", "בו", "אין", "לוקחין", "מהן"]) ∧
    (purchase110 (!d) ≠ examples110 d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhatTheOwnerWouldNotice
