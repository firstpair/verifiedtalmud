import VerifiedTalmud.Catalog
/-! 19b:4. Impure. Yes. -/
namespace Talmud.HundredDaysFirstDays
open Catalog

def words : List String := ["והא", "בטמא", "שנזר", "לא", "מצית", "אמרת", "מדקתני", "הריני", "נזיר", "מאה", "ונטמא", "בתחלת", "מאה", "וקתני", "עד", "שיהו", "לו", "ימים", "ראשונים", "תיובתא"]

abbrev refuted5621 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 6 = ["הריני", "נזיר", "מאה", "ונטמא", "בתחלת", "מאה"]) ∧
    (refuted5621 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["עד", "שיהו", "לו", "ימים", "ראשונים", "תיובתא"]) ∧
    (refuted5621 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HundredDaysFirstDays
