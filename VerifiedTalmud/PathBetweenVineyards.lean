import VerifiedTalmud.Catalog
/-! 24a:1. On a path between vineyards; the flag says whether the bird only hops. A hopping bird stays within sight of its nest. -/
namespace Talmud.PathBetweenVineyards
open Catalog

def words : List String := ["בשביל", "של", "כרמים", "דאם", "איתא", "דמעלמא", "אתי", "כיון", "דמידדי", "לא", "מצי", "אתי", "דכל", "דמידדי", "והדר", "חזי", "ליה", "לקיניה", "מידדי", "ואי", "לא", "לא", "מידדי"]

abbrev fromNearby2718 (hops : Bool) : Bool := hops

theorem textualCase  :
    ((words.drop 0).take 3 = ["בשביל", "של", "כרמים"]) ∧
    (fromNearby2718 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["דכל", "דמידדי", "והדר", "חזי", "ליה", "לקיניה", "מידדי"]) ∧
    (fromNearby2718 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PathBetweenVineyards
