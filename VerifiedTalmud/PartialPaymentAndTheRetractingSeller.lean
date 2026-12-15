import VerifiedTalmud.Catalog
/-! 77b:6. The field price is a thousand zuz and the initial payment two hundred. Compute the unpaid balance without treating it as a damages award. The text favors the buyer on seller retraction. The scaled accounting identity concerns the example alone and does not specify a remedy. -/
namespace Talmud.PartialPaymentAndTheRetractingSeller
open Catalog

def words : List String := ["איבעית", "אימא", "כל", "החוזר", "בו", "ידו", "על", "התחתונה", "לכדתניא", "כל", "החוזר", "בו", "כיצד", "הרי", "שמכר", "שדה", "לחבירו", "באלף", "זוז", "ונתן", "לו", "מעות", "מהן", "מאתים", "זוז", "בזמן", "שהמוכר", "חוזר", "בו", "יד", "לוקח", "על", "העליונה"]

abbrev balance76 (price paid : Nat) := price - paid

theorem textualCase  :
    ((words.drop 14).take 11 = ["שמכר", "שדה", "לחבירו", "באלף", "זוז", "ונתן", "לו", "מעות", "מהן", "מאתים", "זוז"]) ∧
    (balance76 1000 200 = 800 ∧ 5 * 200 = 1000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 25).take 8 = ["בזמן", "שהמוכר", "חוזר", "בו", "יד", "לוקח", "על", "העליונה"]) ∧
    (balance76 (1000*n) (200*n) = 4*(200*n)) := by
  refine ⟨by decide, ?_⟩
  unfold balance76
  omega

end Talmud.PartialPaymentAndTheRetractingSeller
