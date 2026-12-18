import VerifiedTalmud.Catalog
/-! 28b:19. From a baraita; the flag says whether half the windpipe was cut. Cut half and paused. -/
namespace Talmud.HalfTheWindpipe
open Catalog

def words : List String := ["ת\"ש", "שחט", "חצי", "גרגרת", "ושהה", "בה"]

abbrev pause2744 (half : Bool) : Bool := half

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (pause2744 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["שחט", "חצי", "גרגרת", "ושהה", "בה"]) ∧
    (pause2744 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfTheWindpipe
