import VerifiedTalmud.Catalog
/-! 133a:17. On the broad reading of the mishna both a priest and a gentile partner require marking. The baraita requires marking for a priest and exempts the gentile partnership. Its separate exemption for disqualified offerings lies outside this comparison. -/
namespace Talmud.MarkingAnAnimalInPartnership
open Catalog

def words : List String := ["והמשתתף", "עמהן", "צריך", "לרשום:", "ואפילו", "עם", "העובד", "כוכבים", "ורמינהו", "המשתתף", "עם", "כהן", "צריך", "לרשום", "והמשתתף", "עם", "העובד", "כוכבים", "ופסולי", "המוקדשים", "אין", "צריך", "לרשום"]

abbrev mark407 (baraita priest : Bool) := !baraita || priest

theorem textualCase (p : Bool) :
    ((words.drop 0).take 4 = ["והמשתתף", "עמהן", "צריך", "לרשום:"] ∧
     (words.drop 4).take 4 = ["ואפילו", "עם", "העובד", "כוכבים"]) ∧
    (mark407 false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 9).take 5 = ["המשתתף", "עם", "כהן", "צריך", "לרשום"] ∧
     (words.drop 14).take 9 = ["והמשתתף", "עם", "העובד", "כוכבים", "ופסולי", "המוקדשים", "אין", "צריך", "לרשום"]) ∧
    (mark407 true p ≠ mark407 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MarkingAnAnimalInPartnership
