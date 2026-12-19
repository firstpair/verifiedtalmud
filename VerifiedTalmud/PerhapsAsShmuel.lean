import VerifiedTalmud.Catalog
/-! 10b:17. None. Perhaps as Shmuel says. -/
namespace Talmud.PerhapsAsShmuel
open Catalog

def words : List String := ["ומאי", "קושיא", "דלמא", "כדשמואל", "דאמר", "שמואל", "הכא"]

abbrev difficulty3479 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומאי", "קושיא"]) ∧
    (difficulty3479 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["דלמא", "כדשמואל", "דאמר", "שמואל", "הכא"]) ∧
    (difficulty3479 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerhapsAsShmuel
