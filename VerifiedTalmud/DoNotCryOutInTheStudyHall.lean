import VerifiedTalmud.Catalog
/-! 60a:12. What the master told him. Do not cry out about it. -/
namespace Talmud.DoNotCryOutInTheStudyHall
open Catalog

def words : List String := ["אמר", "היינו", "דאמר", "לי", "מר", "חזי", "דלא", "מצווחת", "עלה", "בבי", "מדרשא:"]

abbrev cryOut3583 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אמר", "היינו", "דאמר", "לי", "מר"]) ∧
    (cryOut3583 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["חזי", "דלא", "מצווחת", "עלה", "בבי", "מדרשא:"]) ∧
    (cryOut3583 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotCryOutInTheStudyHall
