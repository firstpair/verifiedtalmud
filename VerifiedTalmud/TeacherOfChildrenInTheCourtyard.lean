import VerifiedTalmud.Catalog
/-! 21a:6–8. The first flag says the children are gentiles, the second that the teacher is the town scribe. The baraitot that let neighbours object are explained as speaking of gentile children. It speaks of the town scribe, whose clients crowd the courtyard; a teacher of Jewish children is not stopped. -/
namespace Talmud.TeacherOfChildrenInTheCourtyard
open Catalog

def paragraph6 : List String := ["מיתיבי", "אחד", "מבני", "חצר", "שביקש", "לעשות", "רופא", "אומן", "וגרדי", "ומלמד", "תינוקות", "בני", "חצר", "מעכבין", "עליו", "הכא", "במאי", "עסקינן", "בתינוקות", "דעכו\"ם"]
def paragraph7 : List String := ["תא", "שמע", "שנים", "שיושבין", "בחצר", "וביקש", "אחד", "מהן", "לעשות", "רופא", "ואומן", "וגרדי", "ומלמד", "תינוקות", "חבירו", "מעכב", "עליו", "ה\"נ", "בתינוקות", "דעכו\"ם"]
def paragraph8 : List String := ["תא", "שמע", "מי", "שיש", "לו", "בית", "בחצר", "השותפין", "ה\"ז", "לא", "ישכירנו", "לא", "לרופא", "ולא", "לאומן", "ולא", "לגרדי", "ולא", "לסופר", "יהודי", "ולא", "לסופר", "ארמאי", "הכא", "במאי", "עסקינן", "בסופר", "מתא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev canProtest (gentileChildren cityScribe : Bool) : Bool := gentileChildren || cityScribe

theorem textualCase (c : Bool) :
    ((words.drop 15).take 5 = ["הכא", "במאי", "עסקינן", "בתינוקות", "דעכו\"ם"]) ∧
    (canProtest true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    ((words.drop 63).take 5 = ["הכא", "במאי", "עסקינן", "בסופר", "מתא"]) ∧
    (canProtest g true = true ∧ canProtest false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TeacherOfChildrenInTheCourtyard
