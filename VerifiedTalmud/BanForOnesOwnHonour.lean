import VerifiedTalmud.Catalog
/-! 17a:1–2. A teacher’s ban binds the student. A student’s ban does not bind the teacher but binds everyone else. In a matter of Heaven the teacher would be bound as well. So the ban was for the student’s own honour. -/
namespace Talmud.BanForOnesOwnHonour
open Catalog

def paragraph1 : List String := ["תלמיד", "שנידה", "לכבודו", "נדויו", "נידוי", "דתניא", "מנודה", "לרב", "מנודה", "לתלמיד", "מנודה", "לתלמיד", "אינו", "מנודה", "לרב", "לרב", "הוא", "דאינו", "מנודה", "הא", "לכולי", "עלמא", "מנודה"]
def paragraph2 : List String := ["למאי", "אי", "במילי", "דשמיא", "(משלי", "כא,", "ל)", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'", "אלא", "לאו", "לכבוד", "עצמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev binding (issuerIsTeacher targetIsTeacher : Bool) := issuerIsTeacher || !targetIsTeacher
abbrev forOwnHonour (heavenlyMatter : Bool) := !heavenlyMatter

theorem textualCase (t : Bool) :
    ((words.drop 6).take 9 = ["מנודה", "לרב", "מנודה", "לתלמיד", "מנודה", "לתלמיד", "אינו", "מנודה", "לרב"]) ∧
    (binding true t = true ∧ binding false true = false ∧ binding false false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    ((words.drop 38).take 4 = ["אלא", "לאו", "לכבוד", "עצמו"]) ∧
    (forOwnHonour h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BanForOnesOwnHonour
