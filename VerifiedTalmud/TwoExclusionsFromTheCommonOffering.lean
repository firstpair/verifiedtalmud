import VerifiedTalmud.Catalog
/-! 11a:3–5. Among the two special offices, the priest’s bull requires both errors. An isolated unwitting act leaves room for the rejected suggestion of an ordinary offering. The ruler’s special offering already covers the unwitting act alone. The question of the additional exclusion remains open here. -/
namespace Talmud.TwoExclusionsFromTheCommonOffering
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "(ויקרא", "ד,", "כז)", "מעם", "הארץ", "פרט", "למשיח", "מעם", "הארץ", "פרט", "לנשיא"]
def paragraph4 : List String := ["והלא", "כבר", "יצאו", "משיח", "לידון", "בפר", "נשיא", "לידון", "בשעיר", "שיכול", "משיח", "על", "העלם", "דבר", "עם", "שגגת", "מעשה", "מביא", "פר", "על", "שגגת", "מעשה", "לחודיה", "מביא", "כשבה", "ושעירה", "ת\"ל", "מעם", "הארץ", "פרט", "למשיח", "מעם", "הארץ", "פרט", "לנשיא"]
def paragraph5 : List String := ["תינח", "משיח", "אלא", "נשיא", "בשגגת", "מעשה", "הוא", "דמייתי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev special146 (priest rulingError actError : Bool) := actError && (!priest || rulingError)

theorem textualCase (r : Bool) :
    ((words.drop 5).take 4 = ["מעם", "הארץ", "פרט", "למשיח"] ∧
     (words.drop 23).take 9 = ["משיח", "על", "העלם", "דבר", "עם", "שגגת", "מעשה", "מביא", "פר"]) ∧
    (special146 true r true = r ∧ special146 true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 44).take 4 = ["מעם", "הארץ", "פרט", "לנשיא"] ∧
     (words.drop 48).take 8 = ["תינח", "משיח", "אלא", "נשיא", "בשגגת", "מעשה", "הוא", "דמייתי"]) ∧
    (special146 false r true = true ∧ (special146 false r true ≠ special146 true r true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoExclusionsFromTheCommonOffering
