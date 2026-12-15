import VerifiedTalmud.Catalog
/-! 47a:6–8. Assume an otherwise eligible son. Count prior paternal children for inheritance and prior opening of the womb for the priestly requirement. Use the proposed identification conditionally. Hold the prior maternal birth fixed. -/
namespace Talmud.FirstbornStatusAfterAPriorMaternalBirth
open Catalog

def paragraph6 : List String := ["תנן", "מי", "שלא", "היו", "לו", "בנים", "ונשא", "אשה", "שכבר", "ילדה", "עודה", "שפחה", "ונשתחררה", "עודה", "עובדת", "כוכבים", "ונתגיירה", "ומשבאתה", "לישראל", "ילדה", "ולדה", "בכור", "לנחלה", "ואינו", "בכור", "לכהן"]
def paragraph7 : List String := ["ילדה", "ממאן", "אילימא", "מישראל", "שלא", "היו", "לו", "בנים", "מאי", "איריא", "גיורת", "ושפחה", "אפילו", "בת", "ישראל", "נמי"]
def paragraph8 : List String := ["אלא", "לאו", "מגר", "שהיו", "לו", "בנים", "ונתגייר", "וקתני", "בכור", "לנחלה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstbornTests (paternalPrior maternalPrior : Bool) := (!paternalPrior, !maternalPrior)
abbrev countedPrior (earlier countEarlier : Bool) := earlier && countEarlier

theorem textualCase (p m : Bool) :
    ((words.drop 1).take 9 = ["מי", "שלא", "היו", "לו", "בנים", "ונשא", "אשה", "שכבר", "ילדה"] ∧
     (words.drop 21).take 5 = ["בכור", "לנחלה", "ואינו", "בכור", "לכהן"]) ∧
    (firstbornTests p m = (true,false) ↔ p = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem consequence (c : Bool) :
    ((words.drop 42).take 10 = ["אלא", "לאו", "מגר", "שהיו", "לו", "בנים", "ונתגייר", "וקתני", "בכור", "לנחלה"]) ∧
    (firstbornTests (countedPrior true c) true = (true,false) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FirstbornStatusAfterAPriorMaternalBirth
