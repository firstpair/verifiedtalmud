import VerifiedTalmud.Catalog
/-! 7b:6–7. Yehuda bar Naḥmani, the interpreter of Reish Lakish, has no catalog entry. He applies the verse about wood and stone to those who appoint an unfit judge. -/
namespace Talmud.UnlearnedJudgeAndInterpreter
open Catalog

def paragraph6 : List String := ["דבי", "נשיאה", "אוקמו", "דיינא", "דלא", "הוה", "גמיר", "א\"ל", "ליהודה", "בר", "נחמני", "מתורגמניה", "דריש", "לקיש", "קום", "עליה", "באמורא", "קם", "גחין", "עליה", "ולא", "א\"ל", "ולא", "מידי"]
def paragraph7 : List String := ["פתח", "ואמר", "(חבקוק", "ב,", "יט)", "הוי", "אומר", "לעץ", "הקיצה", "עורי", "לאבן", "דומם", "הוא", "יורה", "הנה", "הוא", "תפוש", "זהב", "וכסף", "וכל", "רוח", "אין", "בקרבו", "ועתיד", "הקב\"ה", "ליפרע", "ממעמידין", "שנאמר", "(חבקוק", "ב,", "כ)", "וה'", "בהיכל", "קדשו", "הס", "מפניו", "כל", "הארץ"]

def words : List String := paragraph6 ++ paragraph7
abbrev fitJudge (appointed learned : Bool) := appointed && learned
abbrev punished (appointer appointeeUnfit : Bool) := appointer && appointeeUnfit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["אוקמו", "דיינא", "דלא", "הוה", "גמיר"]) ∧
    (fitJudge true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a u : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 49).take 2 = ["ליפרע", "ממעמידין"]) ∧
    (punished a u = true ↔ a = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

end Talmud.UnlearnedJudgeAndInterpreter
