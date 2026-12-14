import VerifiedTalmud.Catalog
/-! 76a:16–18. The flag marks a return; the number is the days that passed. Returning before thirty days voids the condition of the bill. His return also voids the condition, as at Antipatris or Kefar Otnai. -/
namespace Talmud.IfIDoNotReturnInThirtyDays
open Catalog

def paragraph16 : List String := ["מתני׳", "הרי", "זה", "גיטך", "אם", "לא", "באתי", "מכאן", "עד", "שלשים", "יום", "והיה", "הולך", "מיהודה", "לגליל", "הגיע", "לאנטיפרס", "וחזר", "בטל", "תנאו"]
def paragraph17 : List String := ["הרי", "זה", "גיטך", "אם", "לא", "באתי", "מכאן", "עד", "שלשים", "יום", "והיה", "הולך", "מגליל", "ליהודה", "והגיע", "לכפר", "עותנאי", "וחזר", "בטל", "תנאו"]
def paragraph18 : List String := ["הרי", "זה", "גיטך", "אם", "לא", "באתי", "מכאן", "עד", "שלשים", "יום", "והיה", "הולך", "למדינת", "הים", "והגיע", "לעכו", "וחזר", "בטל", "תנאו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev conditionVoid (returnedEarly : Bool) (days : Nat) : Bool := returnedEarly && days < 30

theorem textualCase (r : Bool) :
    ((words.drop 15).take 5 = ["הגיע", "לאנטיפרס", "וחזר", "בטל", "תנאו"]) ∧
    (conditionVoid true 10 = true ∧ conditionVoid r 30 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 54).take 5 = ["והגיע", "לעכו", "וחזר", "בטל", "תנאו"]) ∧
    (conditionVoid false 5 = false ∧ conditionVoid r 31 = false ∧ conditionVoid true 29 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IfIDoNotReturnInThirtyDays
