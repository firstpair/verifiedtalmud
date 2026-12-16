import VerifiedTalmud.Catalog
/-! 65b:8. Under equal twelve-hour day and night units, a night and half a day exceed the twelve-hour wine period by six hours. Taking an even day length of twice h, the addition to the night is h. No specific actual signing delay is asserted. -/
namespace Talmud.TheExtraTimeForSigning
open Catalog

def words : List String := ["ואב\"א", "שאני", "כתובה", "דמגבי", "בה", "טפי", "עד", "דחתמי"]

abbrev interval448 (night day : Nat) := night + day / 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואב\"א", "שאני", "כתובה"]) ∧
    (interval448 12 12 = 18 ∧ interval448 12 12 - 12 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n h : Nat) :
    ((words.drop 3).take 5 = ["דמגבי", "בה", "טפי", "עד", "דחתמי"]) ∧
    (interval448 n (2*h) - n = h) := by
  refine ⟨by decide, ?_⟩
  unfold interval448
  omega

end Talmud.TheExtraTimeForSigning
