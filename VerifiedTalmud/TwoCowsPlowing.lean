import VerifiedTalmud.Catalog
/-! 14a:1. The number of cows plowing. All burn. -/
namespace Talmud.TwoCowsPlowing
open Catalog

def words : List String := ["שתי", "פרות", "היו", "חורשות", "בהר", "המשחה", "כל", "זמן", "ששתיהן", "חורשות", "כל", "העם", "אוכלין", "ניטלת", "אחת", "מהן", "תולין", "לא", "אוכלין", "ולא", "שורפין", "ניטלו", "שתיהן", "התחילו", "כל", "העם", "שורפין:"]

abbrev eat3873 (cows : Nat) : Bool := cows == 2

theorem textualCase  :
    ((words.drop 6).take 7 = ["כל", "זמן", "ששתיהן", "חורשות", "כל", "העם", "אוכלין"]) ∧
    (eat3873 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 6 = ["ניטלו", "שתיהן", "התחילו", "כל", "העם", "שורפין:"]) ∧
    (eat3873 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCowsPlowing
