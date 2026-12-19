import VerifiedTalmud.Catalog
/-! 12a:1. Living. Rejected. -/
namespace Talmud.SukkahNotLivingThings
open Catalog

def words : List String := ["אי", "מה", "חגיגה", "בעלי", "חיים", "אף", "סוכה", "נמי", "בעלי", "חיים"]

abbrev living4137 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "מה", "חגיגה", "בעלי", "חיים"]) ∧
    (living4137 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["אף", "סוכה", "נמי", "בעלי", "חיים"]) ∧
    (living4137 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkahNotLivingThings
