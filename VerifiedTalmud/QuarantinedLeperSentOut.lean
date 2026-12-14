import VerifiedTalmud.Catalog
/-! 8b:13–16. The flags mark an affliction that depends on the body and one that depends only on the days of quarantine. The second flag marks the inclusion learned from the words “all the days”. -/
namespace Talmud.QuarantinedLeperSentOut
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "רבא", "מהכא", "(ויקרא", "יג,", "מה)", "והצרוע", "אשר", "בו", "הנגע", "מי", "שצרעתו", "תלויה", "בגופו", "יצא", "זה", "שאין", "צרעתו", "תלויה", "בגופו", "אלא", "בימים"]
def paragraph14 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "(ויקרא", "יג,", "מו)", "כל", "ימי", "אשר", "הנגע", "בו", "יטמא", "מי", "שצרעתו", "תלויה", "בגופו", "הוא", "דטעון", "שילוח", "ושאין", "צרעתו", "תלויה", "בגופו", "אין", "טעון", "שילוח"]
def paragraph15 : List String := ["וכי", "תימא", "הכי", "נמי", "והא", "קתני", "אין", "בין", "מצורע", "מוסגר", "למצורע", "מוחלט", "אלא", "פריעה", "ופרימה", "הא", "לענין", "שילוח", "ולטמויי", "בביאה", "זה", "וזה", "שוין"]
def paragraph16 : List String := ["א\"ל", "ימי", "כל", "ימי", "לרבות", "מצורע", "מוסגר", "לשילוח"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev rends (bodily byDays : Bool) := bodily && !byDays
abbrev sentOut (bodily included : Bool) := bodily || included

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "מהכא"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["מי", "שצרעתו", "תלויה", "בגופו"]) ∧
    (rends b d = true ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 75).take 7 = ["ימי", "כל", "ימי", "לרבות", "מצורע", "מוסגר", "לשילוח"]) ∧
    (sentOut false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.QuarantinedLeperSentOut
