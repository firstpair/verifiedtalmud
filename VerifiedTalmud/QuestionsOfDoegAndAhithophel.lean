import VerifiedTalmud.Catalog
/-! 15b:13. If the three hundred questions are distinct and each belongs to at least one of the two, at least one scholar accounts for 150 or more even allowing joint questions. The report gives a collective count. Under the same convention equal individual totals force the shared count to be twice the excess over 150. -/
namespace Talmud.QuestionsOfDoegAndAhithophel
open Catalog

def words : List String := ["ואמר", "רבי", "אמי", "תלת", "מאה", "בעיי", "בעו", "דואג", "ואחיתופל", "במגדל", "הפורח", "באויר", "ותנן", "ג'", "מלכים", "וארבעה", "הדיוטות", "אין", "להם", "חלק", "לעולם", "הבא", "אנן", "מה", "תהוי", "עלן", "א\"ל", "שיננא", "טינא", "היתה", "בלבם"]

def distributed (d a both : Nat) := both ≤ d ∧ both ≤ a ∧ d+a = 300+both

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["רבי", "אמי"]) else
  if p = «doeg» then decide ((words.drop 7).take 1 = ["דואג"]) else
  if p = «achitofel» then decide ((words.drop 8).take 1 = ["ואחיתופל"]) else
  false

theorem textualCase (d a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 3).take 6 = ["תלת", "מאה", "בעיי", "בעו", "דואג", "ואחיתופל"]) ∧
    (distributed d a b → 150 ≤ d ∨ 150 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold distributed
  omega

theorem consequence (n b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 0).take 12 = ["ואמר", "רבי", "אמי", "תלת", "מאה", "בעיי", "בעו", "דואג", "ואחיתופל", "במגדל", "הפורח", "באויר"]) ∧
    (distributed n n b → b = 2*(n-150)) := by
  refine ⟨by decide, ?_⟩
  unfold distributed
  omega

end Talmud.QuestionsOfDoegAndAhithophel
