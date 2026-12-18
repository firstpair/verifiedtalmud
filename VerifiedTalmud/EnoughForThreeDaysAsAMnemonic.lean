import VerifiedTalmud.Catalog
/-! 13b:3. Use the six lambs in 13a:11 and two regular offerings per day. Exclude additional festival offerings as in the mnemonic reading. Compare enough for the regular service with actual demand over the three days. The wording does not reserve the stock for the named dates. -/
namespace Talmud.EnoughForThreeDaysAsAMnemonic
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "כדי", "לשבת", "ולא", "קתני", "לשבת", "שמע", "מינה:"]

abbrev stock1982 (days : Nat) := 2*days

theorem textualCase (d : Nat) :
    ((words.drop 0).take 5 = ["דיקא", "נמי", "דקתני", "כדי", "לשבת"]) ∧
    (stock1982 d ≤ 6 ↔ d ≤ 3) := by
  refine ⟨by decide, ?_⟩
  unfold stock1982
  omega

theorem consequence (extra : Nat) :
    ((words.drop 3).take 7 = ["כדי", "לשבת", "ולא", "קתני", "לשבת", "שמע", "מינה:"]) ∧
    (6 < stock1982 3 + extra ↔ 0 < extra) := by
  refine ⟨by decide, ?_⟩
  unfold stock1982
  omega

end Talmud.EnoughForThreeDaysAsAMnemonic
