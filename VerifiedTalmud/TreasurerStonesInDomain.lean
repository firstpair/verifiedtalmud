import VerifiedTalmud.Catalog
/-! 11a:1. Treasurer. His domain. -/
namespace Talmud.TreasurerStonesInDomain
open Catalog

def words : List String := ["בגזבר", "המסורות", "לו", "אבני", "בנין", "עסקינן", "דכל", "היכא", "דמנחה", "ברשותא", "דידיה", "מנחה"]

abbrev domain5535 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["בגזבר", "המסורות", "לו", "אבני", "בנין", "עסקינן"]) ∧
    (domain5535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["דכל", "היכא", "דמנחה", "ברשותא", "דידיה", "מנחה"]) ∧
    (domain5535 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreasurerStonesInDomain
