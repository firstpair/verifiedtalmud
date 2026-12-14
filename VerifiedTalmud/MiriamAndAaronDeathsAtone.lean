import VerifiedTalmud.Catalog
/-! 28a:3–4. The analogy carries the manner of Moses’ death to Miriam. Rabbi Elazar is taken as the amora ben Pedat, who appears here beside Rabbi Ami. Code the red heifer passage as 1 and the priestly garments as 2. Both juxtapositions teach that the death of the righteous atones. -/
namespace Talmud.MiriamAndAaronDeathsAtone
open Catalog

def paragraph3 : List String := ["ואמר", "ר'", "אלעזר", "אף", "מרים", "בנשיקה", "מתה", "אתיא", "שם", "שם", "ממשה", "ומפני", "מה", "לא", "נאמר", "בה", "על", "פי", "ה'", "מפני", "שגנאי", "הדבר", "לאומרו"]
def paragraph4 : List String := ["א\"ר", "אמי", "למה", "נסמכה", "מיתת", "מרים", "לפרשת", "פרה", "אדומה", "לומר", "לך", "מה", "פרה", "אדומה", "מכפרת", "אף", "מיתתן", "של", "צדיקים", "מכפרת", "א\"ר", "אלעזר", "למה", "נסמכה", "מיתת", "אהרן", "לבגדי", "כהונה", "מה", "בגדי", "כהונה", "מכפרין", "אף", "מיתתן", "של", "צדיקים", "מכפרת"]

def words : List String := paragraph3 ++ paragraph4
abbrev diedByKiss (p : Person) := p = «moses» ∨ p = «miriam»
abbrev juxtaposed (p : Person) : Nat := if p = «miriam» then 1 else if p = «aaron» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 24).take 1 = ["אמי"]) else
  if p = «miriam» then decide ((words.drop 4).take 1 = ["מרים"]) else
  if p = «moses» then decide ((words.drop 10).take 1 = ["ממשה"]) else
  if p = «aaron» then decide ((words.drop 48).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 3).take 8 = ["אף", "מרים", "בנשיקה", "מתה", "אתיא", "שם", "שם", "ממשה"]) ∧
    (diedByKiss «miriam» ∧ diedByKiss «moses») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «miriam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 25).take 7 = ["למה", "נסמכה", "מיתת", "מרים", "לפרשת", "פרה", "אדומה"] ∧
     (words.drop 45).take 6 = ["למה", "נסמכה", "מיתת", "אהרן", "לבגדי", "כהונה"]) ∧
    (juxtaposed «miriam» = 1 ∧ juxtaposed «aaron» = 2 ∧ juxtaposed «miriam» ≠ juxtaposed «aaron») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiriamAndAaronDeathsAtone
