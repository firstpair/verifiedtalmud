import VerifiedTalmud.Catalog
/-! 27a:7. The flag says whether the term is “ox”. Its fleece, which a fortiori follows from the ox. -/
namespace Talmud.OxAndSheep
open Catalog

def words : List String := ["שור", "ושה", "דכתב", "רחמנא", "ל\"ל", "שור", "דאפילו", "לגיזת", "זנבו", "ושה", "לגיזותיו", "ולכתוב", "רחמנא", "שור", "דאפילו", "לגיזת", "זנבו", "וכ\"ש", "שה", "לגיזותיו"]

abbrev returnsTailWool2303 (ox : Bool) := ox

theorem textualCase  :
    ((words.drop 5).take 4 = ["שור", "דאפילו", "לגיזת", "זנבו"]) ∧
    (returnsTailWool2303 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["ושה", "לגיזותיו"]) ∧
    (returnsTailWool2303 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxAndSheep
