import VerifiedTalmud.Catalog
/-! 17a:3–4. The number counts years of sickness out of six; the flag marks a slave who can still do needlework, as in Rav Sheshet’s answer. Four years of sickness count as sickness for all six. -/
namespace Talmud.SickSlaveAndNeedlework
open Catalog

def paragraph3 : List String := ["אמר", "מר", "יכול", "אפילו", "חלה", "ת\"ל", "ובשביעית", "יצא", "אפילו", "חלה", "כל", "שש", "והתניא", "חלה", "שלש", "ועבד", "שלש", "אינו", "חייב", "להשלים", "חלה", "כל", "שש", "חייב", "להשלים", "אמר", "רב", "ששת", "בעושה", "מעשה", "מחט"]
def paragraph4 : List String := ["הא", "גופא", "קשיא", "אמרת", "חלה", "שלש", "ועבד", "שלש", "אין", "חייב", "להשלים", "הא", "ארבע", "חייב", "להשלים", "אימא", "סיפא", "חלה", "כל", "שש", "חייב", "להשלים", "הא", "ד'", "אין", "חייב", "להשלים", "הכי", "קאמר", "חלה", "ד'", "נעשה", "כמי", "שחלה", "כל", "שש", "וחייב", "להשלים:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustCompensate (sickYears : Nat) (canDoNeedlework : Bool) : Bool := 4 ≤ sickYears && !canDoNeedlework

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 27).take 1 = ["ששת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 7 = ["חלה", "שלש", "ועבד", "שלש", "אינו", "חייב", "להשלים"]) ∧
    (mustCompensate 3 n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 62).take 5 = ["נעשה", "כמי", "שחלה", "כל", "שש"]) ∧
    (mustCompensate 4 n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SickSlaveAndNeedlework
