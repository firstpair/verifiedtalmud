import VerifiedTalmud.Catalog
/-! 86a:13. Even married. Style. -/
namespace Talmud.BetrothedOrMarried
open Catalog

def words : List String := ["אי", "הכי", "מאי", "איריא", "מאורסת", "אפי'", "נשואה", "נמי", "איידי", "דתנא", "רישא", "מאורסת", "תנא", "נמי", "סיפא", "מאורסת"]

abbrev same4241 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "הכי", "מאי", "איריא", "מאורסת"]) ∧
    (same4241 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["איידי", "דתנא", "רישא", "מאורסת", "תנא", "נמי", "סיפא", "מאורסת"]) ∧
    (same4241 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedOrMarried
