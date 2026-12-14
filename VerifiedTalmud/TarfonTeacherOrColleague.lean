import VerifiedTalmud.Catalog
/-! 84b:5–6. The first flag marks a dispute with his teacher and the second the view that the rule covers colleagues only. His name is abbreviated in the text and is not modeled. Both sides accept the colleague-only rule, so the outcome turns on whether Rabbi Tarfon was the teacher. -/
namespace Talmud.TarfonTeacherOrColleague
open Catalog

def paragraph5 : List String := ["לא", "דכ\"ע", "טעה", "בדבר", "משנה", "חוזר", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "הלכה", "כר\"ע", "מחבירו", "ולא", "מרבו", "ומר", "סבר", "הלכה", "אפי'", "מרבו"]
def paragraph6 : List String := ["ואיבעית", "אימא", "דכ\"ע", "הלכה", "כר\"ע", "מחבירו", "ולא", "מרבו", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "רבי", "טרפון", "רבו", "הוה", "ומ\"ס", "חבירו", "הוה"]

def words : List String := paragraph5 ++ paragraph6
abbrev followsAkiva (againstTeacher onlyColleague : Bool) := !(againstTeacher && onlyColleague)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 35).take 1 = ["טרפון"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 13).take 3 = ["מחבירו", "ולא", "מרבו"] ∧
     (words.drop 16).take 5 = ["ומר", "סבר", "הלכה", "אפי'", "מרבו"]) ∧
    (followsAkiva t c = false ↔ t = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 34).take 4 = ["רבי", "טרפון", "רבו", "הוה"] ∧
     (words.drop 39).take 2 = ["חבירו", "הוה"]) ∧
    (followsAkiva t true = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TarfonTeacherOrColleague
