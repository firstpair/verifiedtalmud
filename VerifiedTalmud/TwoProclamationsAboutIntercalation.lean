import VerifiedTalmud.Catalog
/-! 11a:14. The comparison continues on 11b. Rabban Gamliel mentions colleagues. The suggested possibility of shared office supplies an independent reason to use plural wording. The comparison is with Rabban Shimon ben Gamliel’s personal formulation. This two-explanation model does not decide the historical occasion. -/
namespace Talmud.TwoProclamationsAboutIntercalation
open Catalog

def words : List String := ["תא", "חזי", "מאי", "איכא", "בין"]

abbrev compatible806 (shared consults : Bool) := shared || consults

theorem textualCase  :
    ((words.drop 0).take 5 = ["תא", "חזי", "מאי", "איכא", "בין"]) ∧
    (compatible806 true false = compatible806 false true ∧ compatible806 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 5 = ["תא", "חזי", "מאי", "איכא", "בין"]) ∧
    (compatible806 s true ≠ compatible806 s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoProclamationsAboutIntercalation
