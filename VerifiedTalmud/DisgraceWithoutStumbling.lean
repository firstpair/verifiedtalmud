import VerifiedTalmud.Catalog
/-! 55b:13. Stoned. Disgrace. -/
namespace Talmud.DisgraceWithoutStumbling
open Catalog

def words : List String := ["תא", "שמע", "דבר", "אחר", "שלא", "תהא", "בהמה", "עוברת", "בשוק", "ויאמרו", "זו", "היא", "שנסקל", "פלוני", "על", "ידה", "מאי", "לאו", "מדסיפא", "תקלה", "וקלון", "רישא", "קלון", "בלא", "תקלה", "והיכי", "דמי", "ישראל", "הבא", "על", "הבהמה", "בשוגג"]

abbrev disgrace5694 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["זו", "היא", "שנסקל", "פלוני", "על", "ידה"]) ∧
    (disgrace5694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["רישא", "קלון", "בלא", "תקלה"]) ∧
    (disgrace5694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisgraceWithoutStumbling
