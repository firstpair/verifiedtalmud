import VerifiedTalmud.Catalog
/-! 3b:9–10. If the doubt is whether the egg was laid on a Festival, it will be permitted later, and anything that will become permitted is not nullified even in a thousand. The first flag is that it will become permitted; the second that it is in a majority. A possible tereifa will never become permitted, so it would be nullified by the majority, against the baraita. -/
namespace Talmud.PermittedLaterNeverNullified
open Catalog

def paragraph9 : List String := ["אי", "הכי", "אימא", "סיפא", "נתערבה", "באלף", "כולן", "אסורות", "אי", "אמרת", "בשלמא", "ספק", "יו\"ט", "ספק", "חול", "הוי", "דבר", "שיש", "לו", "מתירין", "וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "באלף", "לא", "בטיל"]
def paragraph10 : List String := ["אלא", "אי", "אמרת", "ספק", "טרפה", "דבר", "שאין", "לו", "מתירין", "היא", "ותבטל", "ברובא"]

def words : List String := paragraph9 ++ paragraph10
abbrev nullifiedByMajority (laterPermitted majority : Bool) := !laterPermitted && majority

theorem textualCase (m : Bool) :
    ((words.drop 20).take 9 = ["וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "באלף", "לא", "בטיל"]) ∧
    (nullifiedByMajority true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 34).take 7 = ["דבר", "שאין", "לו", "מתירין", "היא", "ותבטל", "ברובא"]) ∧
    (nullifiedByMajority false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PermittedLaterNeverNullified
