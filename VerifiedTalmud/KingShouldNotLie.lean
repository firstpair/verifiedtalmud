import VerifiedTalmud.Catalog
/-! 32a:11. Power is the king’s. A king should not lie. -/
namespace Talmud.KingShouldNotLie
open Catalog

def words : List String := ["אמר", "להן", "הא", "אנא", "מקטילנא", "יתכון", "בגזירת", "מלכין", "אמרו", "ליה", "שלטן", "ביד", "מלכא", "ולא", "יאי", "למלכא", "כזב", "מיד", "אלביש", "יתהון", "לבושין", "דארגוון", "ושדי", "מניכא", "דדהבא", "על", "צואריהון"]

abbrev lies3557 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 5 = ["אמרו", "ליה", "שלטן", "ביד", "מלכא"]) ∧
    (lies3557 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["ולא", "יאי", "למלכא", "כזב"]) ∧
    (lies3557 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingShouldNotLie
