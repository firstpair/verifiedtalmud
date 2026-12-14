import VerifiedTalmud.Catalog
/-! 64b:1. Model only the depreciation accepted in this reply. Compare initial and final values in the same units. Assume one initial price and one final price and exclude other cash flows. Exposure to both directions does not mean both occur together. -/
namespace Talmud.DepreciationExposure
open Catalog

def words : List String := ["האי", "קרוב", "לשכר", "ורחוק", "להפסד", "הוא", "אמר", "ליה", "כיון", "דמקבל", "עליה", "זולא", "קרוב", "לזה", "ולזה", "הוא:"]

def downside (initial final : Nat) := initial - final

theorem textualCase (a b : Nat) :
    ((words.drop 8).take 4 = ["כיון", "דמקבל", "עליה", "זולא"]) ∧
    (0 < downside a b ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold downside
  omega

theorem consequence (a b : Nat) :
    ((words.drop 12).take 4 = ["קרוב", "לזה", "ולזה", "הוא:"]) ∧
    (downside a b = 0 ∨ downside b a = 0) := by
  refine ⟨by decide, ?_⟩
  unfold downside
  omega

end Talmud.DepreciationExposure
