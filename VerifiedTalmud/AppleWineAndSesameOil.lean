import VerifiedTalmud.Catalog
/-! 53a:5–6. The flag says whether the item is the primary kind. Permitted: a secondary name. -/
namespace Talmud.AppleWineAndSesameOil
open Catalog

def paragraph5 : List String := ["מתני׳", "הנודר", "מן", "היין", "מותר", "ביין", "תפוחים", "מן", "השמן", "מותר", "בשמן", "שומשמין", "מן", "הדבש", "מותר", "בדבש", "תמרים", "מן"]
def paragraph6 : List String := ["החומץ", "מותר", "בחומץ", "סתוניות", "מן", "הכרישין", "מותר", "בקפלוטות", "מן", "הירק", "מותר", "בירקות", "השדה", "שהוא", "שם", "לוויי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden3359 (primary : Bool) : Bool := primary

theorem textualCase  :
    ((words.drop 1).take 6 = ["הנודר", "מן", "היין", "מותר", "ביין", "תפוחים"]) ∧
    (forbidden3359 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 8 = ["מן", "הירק", "מותר", "בירקות", "השדה", "שהוא", "שם", "לוויי:"]) ∧
    (forbidden3359 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppleWineAndSesameOil
