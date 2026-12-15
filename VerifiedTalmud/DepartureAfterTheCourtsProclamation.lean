import VerifiedTalmud.Catalog
/-! 21b:4. Other covers only months for which messengers are dispatched. Assume the formal proclamation has yet to be heard. Hold other travel conditions fixed and isolate the court announcement requirement. -/
namespace Talmud.DepartureAfterTheCourtsProclamation
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "על", "כולן", "יוצאין", "מבערב", "על", "ניסן", "ועל", "תשרי", "עד", "שישמעו", "מפי", "ב\"ד", "מקודש"]

inductive Month where | nisan | tishrei | other deriving DecidableEq
abbrev leave (m : Month) (heard : Bool) := m == .other || heard

theorem textualCase (m : Month) :
    ((words.drop 3).take 4 = ["על", "כולן", "יוצאין", "מבערב"] ∧
     (words.drop 7).take 4 = ["על", "ניסן", "ועל", "תשרי"]) ∧
    (leave m false = false ↔ m = .nisan ∨ m = .tishrei) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Month) :
    ((words.drop 11).take 5 = ["עד", "שישמעו", "מפי", "ב\"ד", "מקודש"]) ∧
    (leave m true ≠ leave m false ↔ m ≠ .other) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DepartureAfterTheCourtsProclamation
