import VerifiedTalmud.Catalog
/-! 23a:1. The Gemara asks. Also asked. -/
namespace Talmud.BetrothalVersusDivorce
open Catalog

def words : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]

abbrev differ3428 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מאי", "שנא", "רישא"]) ∧
    (differ3428 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ומאי", "שנא", "סיפא"]) ∧
    (differ3428 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalVersusDivorce
