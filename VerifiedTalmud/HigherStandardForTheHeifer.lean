import VerifiedTalmud.Catalog
/-! 113a:13–15. For fear of a grave of the deep beneath them; the first flag marks preparation of the red heifer. The precaution was a higher standard made for the heifer; elsewhere, with no likely grave, none is needed. -/
namespace Talmud.HigherStandardForTheHeifer
open Catalog

def paragraph13 : List String := ["איתיביה", "ר\"ל", "לר'", "יוחנן", "חצירות", "היו", "בירושלים", "בנויות", "על", "הסלע", "ותחתיהן", "חלול", "מפני", "קבר", "התהום", "ומביאין", "נשים", "מעוברות", "ויולדות", "ומגדלות", "שם", "בניהם", "לפרה"]
def paragraph14 : List String := ["ומביאין", "שוורים", "ועל", "גביהן", "דלתות", "ותינוקות", "יושבין", "עליהן", "וכוסות", "של", "אבן", "בידן", "ומלאו", "וישבו", "במקומן"]
def paragraph15 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "מעלה", "עשו", "בפרה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev precaution (forHeifer graveLikely : Bool) : Bool := forHeifer || graveLikely

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["איתיביה", "ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לר'", "יוחנן"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 39).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 12).take 3 = ["מפני", "קבר", "התהום"]) ∧
    (precaution true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 44).take 3 = ["מעלה", "עשו", "בפרה"]) ∧
    (precaution false false = false ∧ precaution true false = true ∧ precaution false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HigherStandardForTheHeifer
