import VerifiedTalmud.Catalog
/-! 30b:1. The flag says whether the items are slippery. They are slippery. -/
namespace Talmud.StrawAndHayAreSlippery
open Catalog

def words : List String := ["תבנו", "וקשו", "תנן", "משום", "דמשרקי:"]

abbrev liable3072 (slippery : Bool) : Bool := slippery

theorem textualCase  :
    ((words.drop 0).take 3 = ["תבנו", "וקשו", "תנן"]) ∧
    (liable3072 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["משום", "דמשרקי:"]) ∧
    (liable3072 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrawAndHayAreSlippery
