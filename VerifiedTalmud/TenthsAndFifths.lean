import VerifiedTalmud.Catalog
/-! 64a:1. Yes. Yes. -/
namespace Talmud.TenthsAndFifths
open Catalog

def words : List String := ["בעישורייתא", "וחומשייתא"]

abbrev measures4384 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בעישורייתא"]) ∧
    (measures4384 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["וחומשייתא"]) ∧
    (measures4384 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenthsAndFifths
