import VerifiedTalmud.Catalog
/-! 20b:9. The flag says whether one follows the first Sage. Offered or not on a festival. -/
namespace Talmud.VowOfferingsOnAFestival
open Catalog

def words : List String := ["במאי", "קא", "מפלגי", "מר", "סבר", "נדרים", "ונדבות", "קרבין", "ביום", "טוב", "ומר", "סבר", "אין", "קרבין", "ביום", "טוב"]

abbrev offered2909 (abbaShaul : Bool) : Bool := abbaShaul

theorem textualCase  :
    ((words.drop 0).take 3 = ["במאי", "קא", "מפלגי"]) ∧
    (offered2909 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 13 = ["מר", "סבר", "נדרים", "ונדבות", "קרבין", "ביום", "טוב", "ומר", "סבר", "אין", "קרבין", "ביום", "טוב"]) ∧
    (offered2909 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowOfferingsOnAFestival
