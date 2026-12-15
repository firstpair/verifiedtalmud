import VerifiedTalmud.Catalog
/-! 22a:15–16. Use the nominal numbers in the two opinions. Compare integer multiples with the majority reading and keep the separate opinion distinct. -/
namespace Talmud.TheNumberAdjacentToForty
open Catalog

def paragraph15 : List String := ["מתני׳", "כמה", "מלקין", "אותו", "ארבעים", "חסר", "אחת", "שנא'", "(דברים", "כה,", "ב)", "במספר", "ארבעים", "מנין", "שהוא", "סמוך", "לארבעים", "ר'", "יהודה", "אומר", "ארבעים", "שלימות", "הוא", "לוקה", "והיכן", "הוא", "לוקה", "את", "היתירה", "בין", "כתפיו"]
def paragraph16 : List String := ["אין", "אומדין", "אותו", "אלא", "במכות", "ראויות", "להשתלש", "אמדוהו", "לקבל", "ארבעים", "ולוקה", "מקצת"]

def words : List String := paragraph15 ++ paragraph16
abbrev majorityCount := 40 - 1
abbrev yehudaCount := 40

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["ארבעים", "חסר", "אחת"] ∧
     (words.drop 17).take 5 = ["ר'", "יהודה", "אומר", "ארבעים", "שלימות"]) ∧
    (majorityCount + 1 = yehudaCount ∧ majorityCount < yehudaCount) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["מנין", "שהוא", "סמוך", "לארבעים"] ∧
     (words.drop 31).take 7 = ["אין", "אומדין", "אותו", "אלא", "במכות", "ראויות", "להשתלש"]) ∧
    (3 * n < 40 ∧ 40 ≤ 3 * (n + 1) ↔ 3 * n = majorityCount) := by
  refine ⟨by decide, ?_⟩
  unfold majorityCount
  omega

end Talmud.TheNumberAdjacentToForty
