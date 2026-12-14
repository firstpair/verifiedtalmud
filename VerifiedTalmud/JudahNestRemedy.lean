import VerifiedTalmud.Catalog
/-! 141a:16. In the stated case the first coordinate records the penalty and the second the duty to release. The input selects Rabbi Yehuda or the Sages. Compare only the two reported views. This does not assume a converse to the general principle. -/
namespace Talmud.JudahNestRemedy
open Catalog

def words : List String := ["מתני׳", "הנוטל", "אם", "על", "הבנים", "ר'", "יהודה", "אומר", "לוקה", "ואינו", "משלח", "וחכמים", "אומרים", "משלח", "ואינו", "לוקה", "זה", "הכלל", "כל", "מצות", "לא", "תעשה", "שיש", "בה", "קום", "עשה", "אין", "לוקין", "עליה:"]

abbrev outcome (judah : Bool) := (judah, !judah)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (p r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["יהודה", "אומר", "לוקה", "ואינו", "משלח"] ∧
     (words.drop 11).take 5 = ["וחכמים", "אומרים", "משלח", "ואינו", "לוקה"]) ∧
    ((outcome true = (p,r) ∨ outcome false = (p,r)) ↔ p ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 11 = ["כל", "מצות", "לא", "תעשה", "שיש", "בה", "קום", "עשה", "אין", "לוקין", "עליה:"]) ∧
    ((outcome a).1 = (outcome b).2 ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JudahNestRemedy
