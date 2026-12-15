import VerifiedTalmud.Catalog
/-! 75b:15–16. Contrast mere mutual deception with withdrawal and assume no ordinary substitute is available. Separate the particular urgent remedies from the general disadvantage on withdrawal. -/
namespace Talmud.WithdrawalFromLossSensitiveWork
open Catalog

def paragraph15 : List String := ["מתני׳", "השוכר", "את", "האומנין", "והטעו", "זה", "את", "זה", "אין", "להם", "זה", "על", "זה", "אלא", "תרעומת", "שכר", "את", "החמר", "ואת", "הקדר", "להביא", "פרייפרין", "וחלילים", "לכלה", "או", "למת", "ופועלין", "להעלות", "פשתנו", "מן", "המשרה", "וכל", "דבר", "שאבד", "וחזרו", "בהן", "מקום", "שאין", "שם", "אדם", "שוכר", "עליהן", "או", "מטען"]
def paragraph16 : List String := ["השוכר", "את", "האומנין", "וחזרו", "בהן", "ידם", "על", "התחתונה"]

def words : List String := paragraph15 ++ paragraph16
abbrev urgentRemedy (withdraw loss replacement : Bool) := withdraw && loss && !replacement

theorem textualCase (l : Bool) :
    ((words.drop 4).take 11 = ["והטעו", "זה", "את", "זה", "אין", "להם", "זה", "על", "זה", "אלא", "תרעומת"] ∧
     (words.drop 31).take 5 = ["וכל", "דבר", "שאבד", "וחזרו", "בהן"]) ∧
    (urgentRemedy true l false ≠ urgentRemedy false l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l r : Bool) :
    ((words.drop 36).take 8 = ["מקום", "שאין", "שם", "אדם", "שוכר", "עליהן", "או", "מטען"] ∧
     (words.drop 47).take 5 = ["וחזרו", "בהן", "ידם", "על", "התחתונה"]) ∧
    (urgentRemedy true l r = true ↔ l = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.WithdrawalFromLossSensitiveWork
