import VerifiedTalmud.Catalog
/-! 63a:14–15. The inputs are the number of times the sensation preceded her period and whether the cycle is of the body. Three times fixes it. The earlier mishna spoke of cycles by days, this one of cycles by bodily sensations; the flag marks the latter. -/
namespace Talmud.CycleBySensationFixedThreeTimes
open Catalog

def paragraph14 : List String := ["מתני׳", "כל", "אשה", "שיש", "לה", "וסת", "דיה", "שעתה", "ואלו", "הן", "הוסתות", "מפהקת", "ומעטשת", "וחוששת", "בפי", "כריסה", "ובשפולי", "מעיה", "ושופעת", "וכמין", "צמרמורות", "אוחזין", "אותה", "וכן", "כיוצא", "בהן", "וכל", "שקבעה", "לה", "שלשה", "פעמים", "הרי", "זה", "וסת"]
def paragraph15 : List String := ["גמ׳", "תנינא", "חדא", "זימנא", "כל", "אשה", "שיש", "לה", "וסת", "דיה", "שעתה", "התם", "בוסתות", "דיומי", "הכא", "בוסתות", "דגופא"]

def words : List String := paragraph14 ++ paragraph15
abbrev fixedCycle (times : Nat) (bodily : Bool) : Bool := bodily && decide (3 ≤ times)

theorem textualCase  :
    ((words.drop 26).take 5 = ["וכל", "שקבעה", "לה", "שלשה", "פעמים"]) ∧
    (fixedCycle 3 true = true ∧ fixedCycle 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 6 = ["התם", "בוסתות", "דיומי", "הכא", "בוסתות", "דגופא"]) ∧
    (fixedCycle 3 false = false ∧ fixedCycle 4 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CycleBySensationFixedThreeTimes
