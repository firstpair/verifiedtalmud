import VerifiedTalmud.Catalog
/-! 64a:6. An animal lacking time is initially unfit but may later qualify. The two flags record prior and present fitness. For a presently unfit animal, past fitness separates rejection from never having qualified. The objection leaves eventual eligibility unsettled. -/
namespace Talmud.NeverFitOrFitAndThenRejected
open Catalog

def words : List String := ["מאי", "טעמא", "דרב", "דיליף", "ממחוסר", "זמן", "מחוסר", "זמן", "לאו", "אע\"ג", "דהשתא", "לא", "חזי", "כי", "הדר", "מיחזי", "שפיר", "דמי", "הכא", "נמי", "לא", "שנא", "מי", "דמי", "התם", "לא", "איתחזי", "כלל", "הכא", "נראה", "ונדחה"]

abbrev timing (onceFit nowFit : Bool) := !onceFit && !nowFit
abbrev rejected (onceFit nowFit : Bool) := onceFit && !nowFit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["מאי", "טעמא", "דרב", "דיליף", "ממחוסר", "זמן"]) ∧
    (timing false false = true ∧ timing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 7 = ["התם", "לא", "איתחזי", "כלל", "הכא", "נראה", "ונדחה"]) ∧
    (timing p false ≠ rejected p false ∧ rejected p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NeverFitOrFitAndThenRejected
