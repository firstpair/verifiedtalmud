import VerifiedTalmud.Catalog
/-! 61a:1. Yes. As if fit. -/
namespace Talmud.AsIfFit
open Catalog

def words : List String := ["כאילו", "הן", "ראויות"]

abbrev fit3612 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["כאילו"]) ∧
    (fit3612 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["הן", "ראויות"]) ∧
    (fit3612 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsIfFit
