import VerifiedTalmud.Catalog
/-! 41b:18–19. The entries indicate the stated time, exclusion by inference and an express negative command in this verse. The objection classifies the daytime exclusion under the positive command from which it is derived. It examines this citation alone. -/
namespace Talmud.TheNightCommandAndTheDaytimeInference
open Catalog

def paragraph18 : List String := ["דכתיב", "(שמות", "יב,", "ח)", "ואכלו", "את", "הבשר", "בלילה", "הזה", "בלילה", "אין", "ביום", "לא"]
def paragraph19 : List String := ["האי", "לאו", "הבא", "מכלל", "עשה", "הוא", "וכל", "לאו", "הבא", "מכלל", "עשה", "עשה"]

def words : List String := paragraph18 ++ paragraph19
abbrev inferred126 (night : Bool) := (night,!night,false)

theorem textualCase  :
    ((words.drop 4).take 5 = ["ואכלו", "את", "הבשר", "בלילה", "הזה"] ∧
     (words.drop 9).take 4 = ["בלילה", "אין", "ביום", "לא"]) ∧
    (inferred126 true = (true,false,false) ∧ inferred126 false = (false,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 13).take 6 = ["האי", "לאו", "הבא", "מכלל", "עשה", "הוא"] ∧
     (words.drop 19).take 6 = ["וכל", "לאו", "הבא", "מכלל", "עשה", "עשה"]) ∧
    ((inferred126 n).2.1 = true → (inferred126 n).2.2 = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheNightCommandAndTheDaytimeInference
