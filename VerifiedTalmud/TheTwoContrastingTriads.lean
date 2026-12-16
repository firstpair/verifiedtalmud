import VerifiedTalmud.Catalog
/-! 113b:2. The last description concerns foregoing insistence on one’s due. Withholding testimony for another and making the specified accusation alone occupy distinct places in the second triad. -/
namespace Talmud.TheTwoContrastingTriads
open Catalog

def words : List String := ["שלשה", "הקדוש", "ברוך", "הוא", "אוהבן", "מי", "שאינו", "כועס", "ומי", "שאינו", "משתכר", "ומי", "שאינו", "מעמיד", "על", "מדותיו", "שלשה", "הקדוש", "ברוך", "הוא", "שונאן", "המדבר", "א'", "בפה", "ואחד", "בלב", "והיודע", "עדות", "בחבירו", "ואינו", "מעיד", "לו", "והרואה", "דבר", "ערוה", "בחבירו", "ומעיד", "בו", "יחידי"]

abbrev praised451 := ["restraint","sobriety","forgiveness"]
abbrev censured451 := ["duplicity","withholding testimony","sole accusation"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["שלשה", "הקדוש", "ברוך", "הוא", "אוהבן"] ∧
     (words.drop 5).take 11 = ["מי", "שאינו", "כועס", "ומי", "שאינו", "משתכר", "ומי", "שאינו", "מעמיד", "על", "מדותיו"]) ∧
    (praised451.length = 3 ∧ praised451.getLast? = some "forgiveness") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["שלשה", "הקדוש", "ברוך", "הוא", "שונאן"] ∧
     (words.drop 26).take 13 = ["והיודע", "עדות", "בחבירו", "ואינו", "מעיד", "לו", "והרואה", "דבר", "ערוה", "בחבירו", "ומעיד", "בו", "יחידי"]) ∧
    (censured451.length = praised451.length ∧ censured451.tail = ["withholding testimony","sole accusation"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoContrastingTriads
