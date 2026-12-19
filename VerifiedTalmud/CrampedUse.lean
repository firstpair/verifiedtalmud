import VerifiedTalmud.Catalog
/-! 57b:4. Cramped use. Also needed. -/
namespace Talmud.CrampedUse
open Catalog

def words : List String := ["ואי", "אשמעינן", "הכא", "משום", "דדחיקא", "תשמישתייהו", "אבל", "התם", "דלא", "דחיקא", "תשמישתייהו", "אימא", "לא", "צריכא"]

abbrev needed4196 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["משום", "דדחיקא", "תשמישתייהו"]) ∧
    (needed4196 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["אבל", "התם", "דלא", "דחיקא", "תשמישתייהו", "אימא", "לא", "צריכא"]) ∧
    (needed4196 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrampedUse
