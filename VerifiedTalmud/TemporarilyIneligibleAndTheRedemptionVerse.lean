import VerifiedTalmud.Catalog
/-! 101a:4. True means fit for sacrifice. The temporary example supplies a later time of fitness. Later means existence of some future eligible time. Model only the permanence component of this derivation. -/
namespace Talmud.TemporarilyIneligibleAndTheRedemptionVerse
open Catalog

def words : List String := ["יכול", "יפדו", "על", "מום", "עובר", "תלמוד", "לאמר", "אשר", "לא", "יקריבו", "ממנה", "קרבן", "לה'", "מי", "שאינה", "קריבה", "לה'", "כל", "עיקר", "יצתה", "זו", "שאינה", "קריבה", "היום", "וקריבה", "למחר"]

abbrev permanent (today later : Bool) := !today && !later

theorem textualCase  :
    ((words.drop 19).take 7 = ["יצתה", "זו", "שאינה", "קריבה", "היום", "וקריבה", "למחר"]) ∧
    (permanent false true = false ∧ permanent false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 13).take 6 = ["מי", "שאינה", "קריבה", "לה'", "כל", "עיקר"]) ∧
    (permanent false l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TemporarilyIneligibleAndTheRedemptionVerse
