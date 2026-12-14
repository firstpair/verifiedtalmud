import VerifiedTalmud.Catalog
/-! 44b:2. Measure both in days. The objection allows the oil to come up to ten days after the offering. A true flag means the oil comes together with the guilt offering. -/
namespace Talmud.OilWithinTenDays
open Catalog

def words : List String := ["אמרו", "לו", "לר\"מ", "והלא", "אדם", "מביא", "אשמו", "עכשיו", "ולוג", "מיכן", "ועד", "עשרה", "ימים", "אמר", "להן", "אף", "אני", "לא", "אמרתי", "אלא", "בבא", "עם", "האשם"]

abbrev together (withOffering : Bool) := withOffering

theorem textualCase (a l d : Nat) :
    ((words.drop 4).take 9 = ["אדם", "מביא", "אשמו", "עכשיו", "ולוג", "מיכן", "ועד", "עשרה", "ימים"]) ∧
    (d ≤ 10 → l = a + d → l - a ≤ 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    ((words.drop 15).take 8 = ["אף", "אני", "לא", "אמרתי", "אלא", "בבא", "עם", "האשם"]) ∧
    (together w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OilWithinTenDays
