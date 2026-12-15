import VerifiedTalmud.Catalog
/-! 23b:6. This is the question’s proposed explanation. The second flag selects the married woman or the enslaved person in the historical rule. Under the suggested account the Sages allow independent acquisition for both. This is not asserted as the final explanation. -/
namespace Talmud.TheProposedTwoCasesOfIndependentAcquisition
open Catalog

def words : List String := ["ובלבד", "שיהא", "הכסף", "משל", "אחרים:", "נימא", "בהא", "קמיפלגי", "דר'", "מאיר", "סבר", "אין", "קנין", "לעבד", "בלא", "רבו", "ואין", "קנין", "לאשה", "בלא", "בעלה", "ורבנן", "סברי", "יש", "קנין", "לעבד", "בלא", "רבו", "ויש", "קנין", "לאשה", "בלא", "בעלה"]

abbrev independent (sages _wife : Bool) := sages

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["מאיר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 10 = ["אין", "קנין", "לעבד", "בלא", "רבו", "ואין", "קנין", "לאשה", "בלא", "בעלה"]) ∧
    (independent false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 10 = ["יש", "קנין", "לעבד", "בלא", "רבו", "ויש", "קנין", "לאשה", "בלא", "בעלה"]) ∧
    (independent true w ≠ independent false w ∧ independent s w = independent s (!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheProposedTwoCasesOfIndependentAcquisition
