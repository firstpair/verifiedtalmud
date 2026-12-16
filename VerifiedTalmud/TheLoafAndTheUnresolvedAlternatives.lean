import VerifiedTalmud.Catalog
/-! 4b:1. Fix the basket conditions discussed on 4a. Treat grain and texture as independent alternatives in the question about removing the loaf. Both textures remain among the candidate wheat cases. The concluding suspension of judgment leaves the benchmark undecided. -/
namespace Talmud.TheLoafAndTheUnresolvedAlternatives
open Catalog

def words : List String := ["בדחטי", "או", "בדשערי", "ברכיכא", "או", "באקושא", "תיקו"]

abbrev loaves277 := ["wheat","barley"].flatMap (fun grain => ["soft","hard"].map (fun texture => (grain,texture)))

theorem textualCase  :
    ((words.drop 0).take 6 = ["בדחטי", "או", "בדשערי", "ברכיכא", "או", "באקושא"]) ∧
    (loaves277.length = 4 ∧ loaves277.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ברכיכא", "או", "באקושא", "תיקו"]) ∧
    (("wheat","soft") ∈ loaves277 ∧ ("wheat","hard") ∈ loaves277) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLoafAndTheUnresolvedAlternatives
