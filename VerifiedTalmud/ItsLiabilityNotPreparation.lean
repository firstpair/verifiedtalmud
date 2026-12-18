import VerifiedTalmud.Catalog
/-! 111b:4. The term is “liability”. “Its liability.” -/
namespace Talmud.ItsLiabilityNotPreparation
open Catalog

def words : List String := ["גמ׳", "האי", "הכשירו", "חיובו", "הוא", "תני", "חיובו:"]

abbrev term3048 : String := "liability"

theorem textualCase  :
    ((words.drop 0).take 5 = ["גמ׳", "האי", "הכשירו", "חיובו", "הוא"]) ∧
    (term3048 = "liability") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["תני", "חיובו:"]) ∧
    (term3048 = "liability") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItsLiabilityNotPreparation
