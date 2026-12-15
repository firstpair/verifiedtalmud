import VerifiedTalmud.Catalog
/-! 8b:17–18. Abaye: when the seller guaranteed the field, he may contest the creditor’s seizure from the buyer, since the buyer will turn to him; Reuven and Shimon are placeholder names, not people. Anyone the model marks as ruling is Abaye. On the first version only with a guarantee; on the version of “some say”, even without one, so the buyer has no grievance against him. The flags mark a guarantee and the later version. -/
namespace Talmud.ReuvenLitigatesWithHisCreditor
open Catalog

def paragraph17 : List String := ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "באחריות", "ואתא", "ב\"ח", "דראובן", "וטרף", "משמעון", "דינא", "הוא", "דאזיל", "ראובן", "ומשתעי", "דינא", "בהדיה", "ולא", "מצי", "א\"ל", "לאו", "בעל", "דברים", "דידי", "את", "דאמר", "ליה", "אי", "מפקת", "מיניה", "עלי", "הדר"]
def paragraph18 : List String := ["ואיכא", "דאמרי", "אפילו", "שלא", "באחריות", "נמי", "דא\"ל", "לא", "ניחא", "לי", "דתהוי", "לשמעון", "תרעומת", "עלי"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayLitigate (guarantee laterVersion : Bool) : Bool := guarantee || laterVersion
abbrev rules (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 7 = ["דאמר", "ליה", "אי", "מפקת", "מיניה", "עלי", "הדר"]) ∧
    (∀ p : Person, rules p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (v g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 6 = ["ואיכא", "דאמרי", "אפילו", "שלא", "באחריות", "נמי"]) ∧
    (mayLitigate true v = true ∧ mayLitigate false false = false ∧ mayLitigate g true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

end Talmud.ReuvenLitigatesWithHisCreditor
