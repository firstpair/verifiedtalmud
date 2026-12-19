import VerifiedTalmud.Catalog
/-! 45b:1. Says. Surely stoned. -/
namespace Talmud.ShallSurelyBeStoned
open Catalog

def words : List String := ["ת\"ל", "סקל", "יסקל:"]

abbrev stoned3950 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ל"]) ∧
    (stoned3950 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["סקל", "יסקל:"]) ∧
    (stoned3950 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShallSurelyBeStoned
