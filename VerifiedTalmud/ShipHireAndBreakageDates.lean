import VerifiedTalmud.Catalog
/-! 70a:1. Rav Pappa permits both charges at 69b:15. The sailors assign rent to pulling and damage to breakage. Track elapsed events. The baraita supports the practice. With both triggers reached, the two liabilities coexist despite having different starting events. -/
namespace Talmud.ShipHireAndBreakageDates
open Catalog

def words : List String := ["ונהגו", "בני", "כופרא", "אגרא", "בשעת", "משיכה", "פגרא", "בשעת", "שבירה", "אטו", "במנהגא", "תליא", "מילתא", "משום", "דמתניתא", "תניא", "מנהגא"]

def context69bp15 : List String := ["אמר", "רב", "פפא", "הלכתא", "ספינה", "אגרא", "ופגרא"]
abbrev charge2125 (damage pulled broken : Bool) := if damage then broken else pulled
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context69bp15.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 9 = ["ונהגו", "בני", "כופרא", "אגרא", "בשעת", "משיכה", "פגרא", "בשעת", "שבירה"]) ∧
    ((charge2125 false p b = true ∧ charge2125 true p b = false) ↔ p = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["אגרא", "בשעת", "משיכה", "פגרא", "בשעת", "שבירה"] ∧
     (words.drop 13).take 4 = ["משום", "דמתניתא", "תניא", "מנהגא"]) ∧
    ((charge2125 false p b = true ∧ charge2125 true p b = true) ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.ShipHireAndBreakageDates
