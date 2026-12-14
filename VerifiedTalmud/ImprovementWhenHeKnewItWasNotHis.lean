import VerifiedTalmud.Catalog
/-! 15b:15–16. The first flag marks that he knew it was not the seller’s, the second the improvement. Rava: ordinarily he recovers money and improvement even if the deed did not specify it; if he knew, he recovers the money but not the improvement. Rava: omitting the guarantee is a scribal error, in loan deeds and in sale deeds alike. -/
namespace Talmud.ImprovementWhenHeKnewItWasNotHis
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "הלכתא", "יש", "לו", "מעות", "ויש", "לו", "שבח", "ואע\"פ", "שלא", "פירש", "לו", "את", "השבח", "הכיר", "בה", "שאינה", "שלו", "ולקחה", "מעות", "יש", "לו", "שבח", "אין", "לו"]
def paragraph16 : List String := ["אחריות", "טעות", "סופר", "הוא", "בין", "בשטרי", "הלואה", "בין", "בשטרי", "מקח", "וממכר"]

def words : List String := paragraph15 ++ paragraph16
abbrev recovers (knewNotHis improvementPart : Bool) : Bool := !(knewNotHis && improvementPart)
abbrev guaranteeImplied (loanDeed saleDeed : Bool) : Bool := loanDeed || saleDeed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (k i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 11 = ["הכיר", "בה", "שאינה", "שלו", "ולקחה", "מעות", "יש", "לו", "שבח", "אין", "לו"]) ∧
    (recovers k i = true ↔ (k = false ∨ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 4 = ["אחריות", "טעות", "סופר", "הוא"]) ∧
    (guaranteeImplied true false = true ∧ guaranteeImplied false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImprovementWhenHeKnewItWasNotHis
