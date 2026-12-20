import VerifiedTalmud.Catalog
/-! 54a:20, 54a:28. For the warning after the father’s death the Rabbis use the end, Rabbi Yehuda the earlier wording. The latter can reserve the end for excluding a second count. Compare allocation of one clause to one role at a time. The animal is not treated as morally responsible. One explanation concerns occasioning the offense and the other continuing public identification. Compare taking either explanation as sufficient with demanding both, without deciding the later dispute. -/
namespace Talmud.ReallocatingAClauseAndTwoGrounds
open Catalog

def paragraph20 : List String := ["ורבנן", "ההוא", "מסיפא", "דקרא", "נפקא", "ערות", "אביך", "היא"]
def paragraph28 : List String := ["מתני׳", "הבא", "על", "הזכור", "ועל", "הבהמה", "והאשה", "המביאה", "את", "הבהמה", "בסקילה", "אם", "אדם", "חטא", "בהמה", "מה", "חטאה", "אלא", "לפי", "שבאה", "לאדם", "תקלה", "על", "ידה", "לפיכך", "אמר", "הכתוב", "תסקל", "ד\"א", "שלא", "תהא", "בהמה", "עוברת", "בשוק", "ויאמרו", "זו", "היא", "שנסקל", "פלוני", "על", "ידה:"]
def context54ap19 : List String := ["ור'", "יהודה", "ההוא", "מיבעי", "ליה", "לאזהרה", "לאשת", "אביו", "לאחר", "מיתה"]
def context54ap18 : List String := ["ורבנן", "אזהרה", "לאשת", "אביו", "מנא", "להו", "נפקא", "להו", "מערות", "אשת", "אביך", "לא", "תגלה"]
def context54ap21 : List String := ["ורבי", "יהודה", "ההוא", "מיבעי", "ליה", "משום", "אשת", "אב", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אשת", "איש"]
def words : List String := paragraph20 ++ paragraph28

def allocation (useEnd forLater : Bool) := useEnd == forLater
def eitherGround (occasion disgrace : Bool) := occasion || disgrace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context54ap19.drop 1).take 9 = ["יהודה", "ההוא", "מיבעי", "ליה", "לאזהרה", "לאשת", "אביו", "לאחר", "מיתה"]) else
  false

theorem endClause (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context54ap18.drop 8).take 5 = ["מערות", "אשת", "אביך", "לא", "תגלה"] ∧
     (context54ap21.drop 10).take 6 = ["ואי", "אתה", "מחייבו", "משום", "אשת", "איש"] ∧
     (words.drop 2).take 6 = ["מסיפא", "דקרא", "נפקא", "ערות", "אביך", "היא"]) ∧
    (allocation true r ≠ allocation false r ∧ (allocation true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem twoReasons (o d : Bool) :
    ((words.drop 19).take 6 = ["אם", "אדם", "חטא", "בהמה", "מה", "חטאה"] ∧
     (words.drop 27).take 5 = ["שבאה", "לאדם", "תקלה", "על", "ידה"] ∧
     (words.drop 37).take 5 = ["שלא", "תהא", "בהמה", "עוברת", "בשוק"]) ∧
    (eitherGround o d ≠ (o && d) ↔ o ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.ReallocatingAClauseAndTwoGrounds
