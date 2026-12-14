import VerifiedTalmud.Catalog
/-! 81a:9–10. The flags record whether the woman is removed from the second husband and from the first. Apply one yes-or-no trait to the earlier and the later generations. The saying, reported in the name of Rabbi Yehuda bar Ilai, asserts that they differ. -/
namespace Talmud.RumorAboutFirstChildren
open Catalog

def paragraph9 : List String := ["א\"כ", "אתה", "מוציא", "לעז", "על", "בניו", "של", "ראשון", "כיון", "דמשני", "הוא", "דמפקינן", "לה", "ומראשון", "לא", "מפקינן", "לה", "אתי", "למימר", "סמוך", "למיתה", "גרשה"]
def paragraph10 : List String := ["אמר", "רבב\"ח", "א\"ר", "יוחנן", "משום", "רבי", "יהודה", "בר", "אילעי", "בא", "וראה", "שלא", "כדורות", "הראשונים", "דורות", "האחרונים"]

def words : List String := paragraph9 ++ paragraph10
abbrev slander (second first : Bool) := second && !first

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 3 = ["יהודה", "בר", "אילעי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["דמשני", "הוא", "דמפקינן", "לה", "ומראשון", "לא", "מפקינן", "לה"]) ∧
    (slander a b = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 5 = ["שלא", "כדורות", "הראשונים", "דורות", "האחרונים"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RumorAboutFirstChildren
