import VerifiedTalmud.Catalog
/-! 19a:15–16. The flags say whether the water source is fixed and whether its water stands. Each example covers a case the other misses. -/
namespace Talmud.BothExamplesNeeded
open Catalog

def paragraph15 : List String := ["אטו", "מי", "לא", "קתני", "אמת", "המים", "וקתני", "נברכת", "הכובסין"]
def paragraph16 : List String := ["הנהו", "צריכי", "דאי", "תנא", "אמת", "המים", "משום", "דקביעא", "אבל", "נברכת", "הכובסין", "דלא", "קביעא", "אימא", "לא", "ואי", "תנא", "נברכת", "הכובסין", "משום", "דקוו", "וקיימי", "אבל", "אמת", "המים", "לא", "צריכא:"]

def words : List String := paragraph15 ++ paragraph16
abbrev byChannel2234 (fixed _standing : Bool) := fixed
abbrev byPool2234 (_fixed standing : Bool) := standing

theorem textualCase  :
    ((words.drop 9).take 8 = ["הנהו", "צריכי", "דאי", "תנא", "אמת", "המים", "משום", "דקביעא"]) ∧
    (byChannel2234 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["ואי", "תנא", "נברכת", "הכובסין", "משום", "דקוו", "וקיימי"]) ∧
    (byPool2234 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothExamplesNeeded
