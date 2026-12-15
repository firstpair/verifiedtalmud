import VerifiedTalmud.Catalog
/-! 57b:16–17. The baraita includes blemished animals, undomesticated animals and birds; the flags mark a domestic animal, an undomesticated animal and a bird. What you slaughter far away you eat, excluding non-sacred animals slaughtered in the courtyard, which may not be eaten; the flags mark slaughter in the courtyard and a sacred animal. -/
namespace Talmud.NonSacredSlaughteredInTheCourtyard
open Catalog

def paragraph16 : List String := ["ואין", "לי", "אלא", "תמימים", "הראוים", "ליקרב", "מנין", "לרבות", "בעלי", "מומין", "מרבה", "אני", "את", "בעלי", "מומים", "שכן", "מין", "המכשיר", "מנין", "לרבות", "את", "החיה", "מרבה", "אני", "את", "החיה", "שהיא", "בשחיטה", "כבהמה", "מנין", "לרבות", "את", "העופות", "תלמוד", "לומר", "ושחטו", "ושחט", "אותו", "ושחט", "אותו"]
def paragraph17 : List String := ["יכול", "לא", "ישחוט", "ואם", "שחט", "יהא", "מותר", "תלמוד", "לומר", "כי", "ירחק", "ממך", "המקום", "וזבחת", "ואכלת", "מה", "שאתה", "זובח", "ברחוק", "מקום", "אתה", "אוכל", "ואי", "אתה", "אוכל", "מה", "שאתה", "זובח", "במקום", "קרוב", "פרט", "לחולין", "שנשחטו", "בעזרה"]

def words : List String := paragraph16 ++ paragraph17
abbrev forbiddenInCourtyard (domestic wild bird : Bool) : Bool := domestic || wild || bird
abbrev mayEat (inCourtyard sacred : Bool) : Bool := sacred || !inCourtyard

theorem textualCase (b : Bool) :
    ((words.drop 29).take 4 = ["מנין", "לרבות", "את", "העופות"]) ∧
    (forbiddenInCourtyard false true false = true ∧ forbiddenInCourtyard false false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 70).take 4 = ["פרט", "לחולין", "שנשחטו", "בעזרה"]) ∧
    (mayEat true false = false ∧ mayEat false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NonSacredSlaughteredInTheCourtyard
