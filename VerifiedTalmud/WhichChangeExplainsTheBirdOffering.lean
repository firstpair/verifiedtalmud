import VerifiedTalmud.Catalog
/-! 66b:9–10. Fix the offering and designation of the quoted clause. True selects Yehoshua. The model records support by this argument only. The question challenges that extension. Lack of support here leaves the final ruling open. -/
namespace Talmud.WhichChangeExplainsTheBirdOffering
open Catalog

def paragraph9 : List String := ["אימא", "סיפא", "עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "ר\"א", "אומר", "מועלין", "בה", "ר'", "יהושע", "אומר", "אין", "מועלין", "בה", "דשני", "במאי"]
def paragraph10 : List String := ["אילימא", "במיצוי", "אימר", "דאמר", "ר'", "יהושע", "דשני", "במליקה", "במיצוי", "מי", "אמר"]

def words : List String := paragraph9 ++ paragraph10
abbrev supportsExemption (yehoshua changedFirst : Bool) := yehoshua && changedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 10 = ["ר\"א", "אומר", "מועלין", "בה", "ר'", "יהושע", "אומר", "אין", "מועלין", "בה"] ∧
     (words.drop 24).take 6 = ["אימר", "דאמר", "ר'", "יהושע", "דשני", "במליקה"]) ∧
    (supportsExemption y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 9 = ["אימר", "דאמר", "ר'", "יהושע", "דשני", "במליקה", "במיצוי", "מי", "אמר"]) ∧
    (supportsExemption true true ≠ supportsExemption true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichChangeExplainsTheBirdOffering
