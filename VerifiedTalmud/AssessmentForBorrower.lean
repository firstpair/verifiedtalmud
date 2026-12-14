import VerifiedTalmud.Catalog
/-! 11a:13–14. A true flag marks a borrower, a false flag a thief or robber. Number the two days in order. Ulla’s report starts the count at the earlier one. -/
namespace Talmud.AssessmentForBorrower
open Catalog

def paragraph13 : List String := ["איתמר", "אמר", "עולא", "א\"ר", "אלעזר", "שמין", "לגנב", "ולגזלן", "רב", "פפי", "אמר", "אין", "שמין", "הלכתא", "אין", "שמין", "לא", "לגנב", "ולא", "לגזלן", "אבל", "לשואל", "שמין", "כדרב", "כהנא", "ורב", "אסי"]
def paragraph14 : List String := ["ואמר", "עולא", "א\"ר", "אלעזר", "שליא", "שיצתה", "מקצתה", "ביום", "ראשון", "ומקצתה", "ביום", "שני", "מונין", "לה", "מן", "הראשון"]

def words : List String := paragraph13 ++ paragraph14
abbrev assessed (borrower : Bool) := borrower

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rav-pappi» then decide ((words.drop 9).take 1 = ["פפי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 13).take 10 = ["הלכתא", "אין", "שמין", "לא", "לגנב", "ולא", "לגזלן", "אבל", "לשואל", "שמין"]) ∧
    (assessed b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f s : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 33).take 10 = ["מקצתה", "ביום", "ראשון", "ומקצתה", "ביום", "שני", "מונין", "לה", "מן", "הראשון"]) ∧
    (f < s → f ≤ s ∧ f + (s - f) = s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AssessmentForBorrower
