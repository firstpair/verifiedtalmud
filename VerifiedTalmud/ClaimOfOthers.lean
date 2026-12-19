import VerifiedTalmud.Catalog
/-! 51b:6. Claim. Admission. -/
namespace Talmud.ClaimOfOthers
open Catalog

def words : List String := ["אי", "הכי", "טענת", "עצמו", "טענת", "אחרים", "הוא", "טענת", "אחרים", "והודאת", "עצמו"]

abbrev others5608 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אי", "הכי", "טענת", "עצמו"]) ∧
    (others5608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["טענת", "אחרים", "והודאת", "עצמו"]) ∧
    (others5608 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClaimOfOthers
