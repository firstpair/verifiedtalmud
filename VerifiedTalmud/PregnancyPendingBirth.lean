import VerifiedTalmud.Catalog
/-! 36a:2. The three routes in Rava’s reconstruction during a pregnancy with a potentially viable child. No assumption about the outcome after birth. -/
namespace Talmud.PregnancyPendingBirth
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "הכונס", "יבמתו", "ונמצאת", "מעוברת", "הרי", "זו", "לא", "תנשא", "צרתה", "שמא", "יהא", "ולד", "בן", "קיימא", "וביאת", "מעוברת", "לא", "שמה", "ביאה", "וחליצת", "מעוברת", "לא", "שמה", "חליצה", "והולד", "אינו", "פוטר", "עד", "שיצא", "לאויר", "העולם"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false
def stillBlocked (unionValid releaseValid childReleases : Bool) := !(unionValid || releaseValid || childReleases)

theorem prenatal :
    named «rava» = true ∧
    (words.drop 19).take 5 = ["וביאת", "מעוברת", "לא", "שמה", "ביאה"] ∧
    (words.drop 24).take 5 = ["וחליצת", "מעוברת", "לא", "שמה", "חליצה"] ∧
    (words.drop 29).take 7 = ["והולד", "אינו", "פוטר", "עד", "שיצא", "לאויר", "העולם"] ∧
    (stillBlocked false false false = true) := by
  decide

theorem dependence (a b c : Bool) :
    named «rava» = true ∧
    (words.drop 9).take 10 = ["הרי", "זו", "לא", "תנשא", "צרתה", "שמא", "יהא", "ולד", "בן", "קיימא"] ∧
    (stillBlocked a b c = true ↔ a = false ∧ b = false ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

end Talmud.PregnancyPendingBirth
