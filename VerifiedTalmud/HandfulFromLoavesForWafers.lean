import VerifiedTalmud.Catalog
/-! 106a:1. The flags say whether the handful is from loaves and whether it serves the wafers. From wafers for loaves. -/
namespace Talmud.HandfulFromLoavesForWafers
open Catalog

def words : List String := ["ומרקיקין", "וקא", "קמיץ", "מחלות", "ארקיקין", "ומרקיקין", "אחלות"]

abbrev crossed2848 (fromLoaves forWafers : Bool) : Bool := fromLoaves == forWafers

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומרקיקין", "וקא", "קמיץ", "מחלות", "ארקיקין"]) ∧
    (crossed2848 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["ומרקיקין", "אחלות"]) ∧
    (crossed2848 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulFromLoavesForWafers
