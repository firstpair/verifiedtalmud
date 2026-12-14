import VerifiedTalmud.Catalog
/-! 17b:7–9. The first flag marks days of impurity, the second days of confirmed leprosy. Days of impurity do not count; the baraita seeks to derive leprosy from them, and the derivation is refuted because impurity also cancels the earlier days. A nazirite in a cemetery, whose hair is fit for shaving, does not count those days; all the more the days of leprosy, when his hair is not fit for shaving. Clean days count. -/
namespace Talmud.NaziriteDaysOfLeprosy
open Catalog

def paragraph7 : List String := ["ת\"ש", "אין", "לי", "אלא", "ימי", "טומאתו", "שאין", "עולין", "לו", "מן", "המנין", "ימי", "חלוטו", "מנין", "ודין", "הוא", "מה", "ימי", "טומאתו", "מגלח", "ומביא", "קרבן", "אף", "ימי", "חלוטו", "מגלח", "ומביא", "קרבן", "ומה", "ימי", "טומאתו", "אין", "עולין", "לו", "מן", "המנין", "אף", "ימי", "חלוטו", "אין", "עולין", "לו", "מן", "המנין"]
def paragraph8 : List String := ["לא", "אם", "אמרת", "בימי", "טומאתו", "שכן", "מבטל", "בהן", "את", "הקודמין", "לפיכך", "אין", "עולין", "לו", "מן", "המנין", "תאמר", "בימי", "חלוטו", "שאינו", "מבטל", "את", "הקודמין", "לפיכך", "עולין", "לו", "מן", "המנין"]
def paragraph9 : List String := ["אמרת", "ומה", "נזיר", "בקבר", "ששערו", "ראוי", "לתגלחת", "אין", "עולין", "לו", "מן", "המנין", "ימי", "חלוטו", "שאין", "ראוי", "לתגלחת", "לא", "כ\"ש", "שאין", "עולין", "לו", "מן", "המנין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev countsTowardTerm (impureDays leprosyDays : Bool) := !impureDays && !leprosyDays

theorem textualCase (l : Bool) :
    ((words.drop 16).take 6 = ["מה", "ימי", "טומאתו", "מגלח", "ומביא", "קרבן"]) ∧
    (countsTowardTerm true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (i : Bool) :
    ((words.drop 84).take 5 = ["ימי", "חלוטו", "שאין", "ראוי", "לתגלחת"]) ∧
    (countsTowardTerm i true = false ∧ countsTowardTerm false false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.NaziriteDaysOfLeprosy
