import VerifiedTalmud.Catalog
/-! 28a:13. A false flag means sharpening in the ordinary way. A true flag means passing one knife over another. -/
namespace Talmud.SharpeningOnFestival
open Catalog

def words : List String := ["מתני׳", "אין", "משחיזין", "את", "הסכין", "ביום", "טוב", "אבל", "משיאה", "על", "גבי", "חברתה:"]

abbrev allowedAct (onAnotherKnife : Bool) := onAnotherKnife

theorem textualCase (a : Bool) :
    ((words.drop 1).take 6 = ["אין", "משחיזין", "את", "הסכין", "ביום", "טוב"]) ∧
    (allowedAct false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    ((words.drop 7).take 5 = ["אבל", "משיאה", "על", "גבי", "חברתה:"]) ∧
    (allowedAct k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SharpeningOnFestival
