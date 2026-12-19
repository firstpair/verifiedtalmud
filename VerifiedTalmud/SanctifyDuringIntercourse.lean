import VerifiedTalmud.Catalog
/-! 71a:1. Yes. Intercourse. -/
namespace Talmud.SanctifyDuringIntercourse
open Catalog

def words : List String := ["ויקדש", "עצמו", "בשעת", "תשמיש"]

abbrev sanctify5264 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ויקדש"]) ∧
    (sanctify5264 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["עצמו", "בשעת", "תשמיש"]) ∧
    (sanctify5264 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctifyDuringIntercourse
