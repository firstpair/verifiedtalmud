import VerifiedTalmud.Catalog
/-! 2a:1. Fourth day. Fifth. -/
namespace Talmud.VirginOnWednesday
open Catalog

def words : List String := ["מתני׳", "בתולה", "נשאת", "ליום", "הרביעי", "ואלמנה", "ליום", "החמישי", "שפעמים", "בשבת", "בתי", "דינין", "יושבין", "בעיירות", "ביום", "השני", "וביום", "החמישי", "שאם", "היה", "לו", "טענת", "בתולים", "היה", "משכים", "לבית", "דין:"]

abbrev day4327 : Nat := 4

theorem textualCase  :
    ((words.drop 1).take 4 = ["בתולה", "נשאת", "ליום", "הרביעי"]) ∧
    (day4327 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["ואלמנה", "ליום", "החמישי"]) ∧
    (day4327 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VirginOnWednesday
