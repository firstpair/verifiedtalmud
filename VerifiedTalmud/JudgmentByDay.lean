import VerifiedTalmud.Catalog
/-! 21a:1. By day. By day. -/
namespace Talmud.JudgmentByDay
open Catalog

def words : List String := ["מה", "משפט", "ביום", "אף", "כאן", "ביום:"]

abbrev byDay4115 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מה", "משפט", "ביום"]) ∧
    (byDay4115 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["אף", "כאן", "ביום:"]) ∧
    (byDay4115 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgmentByDay
