import VerifiedTalmud.Catalog
/-! 40b:1. The flag says whether the stalk regrows. Fruit of the ground. -/
namespace Talmud.StalkNotRegrowing
open Catalog

def words : List String := ["אבל", "היכא", "דכי", "שקלת", "ליה", "לפירי", "ליתיה", "לגווזא", "דהדר", "מפיק", "לא", "מברכינן", "עליה", "בורא", "פרי", "העץ", "אלא", "בפה\"א:"]

abbrev treeBlessing3747 (regrows : Bool) : Bool := regrows

theorem textualCase  :
    ((words.drop 0).take 10 = ["אבל", "היכא", "דכי", "שקלת", "ליה", "לפירי", "ליתיה", "לגווזא", "דהדר", "מפיק"]) ∧
    (treeBlessing3747 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 2 = ["אלא", "בפה\"א:"]) ∧
    (treeBlessing3747 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StalkNotRegrowing
