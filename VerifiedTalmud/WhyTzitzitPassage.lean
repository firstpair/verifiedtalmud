import VerifiedTalmud.Catalog
/-! 12b:19. Passage. Asked. -/
namespace Talmud.WhyTzitzitPassage
open Catalog

def words : List String := ["פרשת", "ציצית", "מפני", "מה", "קבעוה"]

abbrev fixed4658 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["פרשת", "ציצית"]) ∧
    (fixed4658 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מפני", "מה", "קבעוה"]) ∧
    (fixed4658 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTzitzitPassage
