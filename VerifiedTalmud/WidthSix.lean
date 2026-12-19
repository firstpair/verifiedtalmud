import VerifiedTalmud.Catalog
/-! 101a:1. Of niches. Six. -/
namespace Talmud.WidthSix
open Catalog

def words : List String := ["ורחבן", "ששה"]

abbrev width5401 : Nat := 6

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורחבן"]) ∧
    (width5401 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["ששה"]) ∧
    (width5401 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidthSix
