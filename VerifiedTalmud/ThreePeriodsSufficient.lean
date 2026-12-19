import VerifiedTalmud.Catalog
/-! 9b:15. Passed. Her time suffices. -/
namespace Talmud.ThreePeriodsSufficient
open Catalog

def words : List String := ["אמר", "מר", "עברו", "עליה", "שלש", "עונות", "דיה", "שעתה"]

abbrev sufficient4956 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אמר", "מר", "עברו", "עליה", "שלש", "עונות"]) ∧
    (sufficient4956 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["דיה", "שעתה"]) ∧
    (sufficient4956 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePeriodsSufficient
