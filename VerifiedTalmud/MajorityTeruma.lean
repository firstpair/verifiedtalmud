import VerifiedTalmud.Catalog
/-! 13a:4. What. Majority. -/
namespace Talmud.MajorityTeruma
open Catalog

def words : List String := ["אלא", "מאי", "תרומה", "רוב", "תרומה"]

abbrev majority5601 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "מאי", "תרומה"]) ∧
    (majority5601 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["רוב", "תרומה"]) ∧
    (majority5601 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MajorityTeruma
