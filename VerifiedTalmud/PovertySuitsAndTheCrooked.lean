import VerifiedTalmud.Catalog
/-! 9b:12–13. Shmuel, or by another version Rav Yosef. Elijah’s exposition is addressed to bar Hei Hei, or by another version to a Rabbi Elazar who is not linked. The crooked that cannot be made straight is one who fathered a mamzer through a forbidden union; without a child the description does not apply. -/
namespace Talmud.PovertySuitsAndTheCrooked
open Catalog

def paragraph12 : List String := ["א\"ל", "אליהו", "לבר", "הי", "הי", "וא\"ל", "לר'", "אלעזר", "מאי", "דכתיב", "(ישעיהו", "מח,", "י)", "הנה", "צרפתיך", "ולא", "בכסף", "בחרתיך", "בכור", "עוני", "מלמד", "שחזר", "הקב\"ה", "על", "כל", "מדות", "טובות", "ליתן", "לישראל", "ולא", "מצא", "אלא", "עניות", "אמר", "שמואל", "ואיתימא", "רב", "יוסף", "היינו", "דאמרי", "אינשי", "יאה", "עניותא", "ליהודאי", "כי", "ברזא", "סומקא", "לסוסיא", "חיורא:"]
def paragraph13 : List String := ["ר'", "שמעון", "בן", "מנסיא", "אומר", "אי", "זה", "הוא", "מעוות", "לא", "יוכל", "לתקון", "זה", "הבא", "על", "הערוה", "והוליד", "ממנה", "ממזר", "וכו':", "הוליד", "אין", "לא", "הוליד", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev sayer (otherVersion : Bool) : Person := if otherVersion then «rav-yosef-b-chiyya» else «shmuel-(amora)»
abbrev crooked (forbiddenUnion fatheredMamzer : Bool) := forbiddenUnion && fatheredMamzer

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 1).take 2 = ["אליהו", "לבר"]) else
  if p = «ben-he-he» then decide ((words.drop 2).take 3 = ["לבר", "הי", "הי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 3 = ["אמר", "שמואל", "ואיתימא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 36).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 50).take 3 = ["שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     inPassage «ben-he-he» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 33).take 5 = ["אמר", "שמואל", "ואיתימא", "רב", "יוסף"]) ∧
    (sayer false = «shmuel-(amora)» ∧ sayer true = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u f : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «ben-he-he» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 69).take 5 = ["הוליד", "אין", "לא", "הוליד", "לא"]) ∧
    ((crooked true f = true ↔ f = true) ∧ crooked u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

end Talmud.PovertySuitsAndTheCrooked
