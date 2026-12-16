import VerifiedTalmud.Catalog
/-! 23b:6. The argument treats a solid foot as satisfying the weaker feature. The pigeon lacks even that feature, though both lack split hooves. Two possible acceptance tests both reject the pigeon and disagree about the solid foot. This counterexample leaves the dilemma open. -/
namespace Talmud.TheMissingFeatureInThePigeonAnalogy
open Catalog

def words : List String := ["הכי", "השתא", "התם", "לא", "פרסות", "איכא", "ולא", "פרסה", "איכא", "הכא", "נהי", "דפרסות", "ליכא", "פרסה", "מיהא", "איכא"]

abbrev features757 (solid split : Bool) := (solid, split)

theorem textualCase  :
    ((words.drop 2).take 7 = ["התם", "לא", "פרסות", "איכא", "ולא", "פרסה", "איכא"] ∧
     (words.drop 9).take 7 = ["הכא", "נהי", "דפרסות", "ליכא", "פרסה", "מיהא", "איכא"]) ∧
    ((features757 false false).2 = (features757 true false).2 ∧ features757 false false ≠ features757 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["פרסה", "מיהא", "איכא"]) ∧
    (∃ f g : Bool × Bool → Bool, f (features757 false false) = false ∧ g (features757 false false) = false ∧ f (features757 true false) ≠ g (features757 true false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Prod.fst, Prod.snd, by decide⟩

end Talmud.TheMissingFeatureInThePigeonAnalogy
