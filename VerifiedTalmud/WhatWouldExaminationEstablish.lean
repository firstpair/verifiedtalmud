import VerifiedTalmud.Catalog
/-! 155b:1. The objection provisionally assumes proof of age twenty suffices. On that assumption the observed signs cannot change the conclusion. The next answer qualifies this premise. With the age premise absent, the two observations differ in this model. It represents the question before the reply about further signs. -/
namespace Talmud.WhatWouldExaminationEstablish
open Catalog

def words : List String := ["היינו", "דקאתו", "ואמרו", "ליה", "מהו", "לבודקו", "אלא", "אי", "אמרת", "מבן", "עשרים", "כי", "בדקו", "ליה", "מאי", "הוי", "והא", "תנן", "בן", "עשרים", "שלא", "הביא", "שתי", "שערות", "יביאו", "ראיה", "שהוא", "בן", "עשרים", "והוא", "הסריס", "לא", "חולץ", "ולא", "מיבם"]

abbrev adult540 (ageProof signs : Bool) := ageProof || signs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["ואמרו", "ליה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 2 = ["מהו", "לבודקו"] ∧
     (words.drop 6).take 10 = ["אלא", "אי", "אמרת", "מבן", "עשרים", "כי", "בדקו", "ליה", "מאי", "הוי"]) ∧
    (adult540 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 11 = ["בן", "עשרים", "שלא", "הביא", "שתי", "שערות", "יביאו", "ראיה", "שהוא", "בן", "עשרים"]) ∧
    (adult540 a true ≠ adult540 a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhatWouldExaminationEstablish
