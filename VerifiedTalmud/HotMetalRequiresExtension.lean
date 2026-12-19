import VerifiedTalmud.Catalog
/-! 75a:11. The answer requires an additional inclusion for heated metal. The burning wood coal alone needs no further verse among these two cases. -/
namespace Talmud.HotMetalRequiresExtension
open Catalog

def words : List String := ["א\"ל", "גחלת", "של", "עץ", "לא", "איצטריך", "קרא", "לרבויי", "כי", "איצטריך", "קרא", "לגחלת", "של", "מתכת"]

inductive Coal where
  | heatedMetal
  | burningWood
def requiresInclusion : Coal → Bool
  | .heatedMetal => true
  | .burningWood => false

theorem textualCase  :
    ((words.drop 8).take 6 = ["כי", "איצטריך", "קרא", "לגחלת", "של", "מתכת"]) ∧
    (requiresInclusion .heatedMetal = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Coal) :
    ((words.drop 1).take 7 = ["גחלת", "של", "עץ", "לא", "איצטריך", "קרא", "לרבויי"]) ∧
    (requiresInclusion x = false ↔ x = .burningWood) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [requiresInclusion]

end Talmud.HotMetalRequiresExtension
