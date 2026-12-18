import VerifiedTalmud.Catalog
/-! The question on 60a asks why the sages praise the seller. Model the market rate as the lowest available price among comparable offers. The answer on 60b concerns the market rate. Keep earlier offers available. Either order gives the same minimum, bounded by the first reduced rate. -/
namespace Talmud.TheMarketRateAtThePageBreak
open Catalog

def earlier : List String := ["ולא", "יפחות", "את", "השער", "וחכ\"א", "זכור", "לטוב", "וכו':", "מאי", "טעמא", "דרבנן"]
def later : List String := ["משום", "דקא", "מרווח", "לתרעא:"]

abbrev rate1883 (old offer : Nat) := min old offer

theorem textualCase (a b : Nat) :
    (earlier.take 4 = ["ולא","יפחות","את","השער"] ∧ later = ["משום","דקא","מרווח","לתרעא:"]) ∧
    (rate1883 a b < a ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold rate1883
  omega

theorem consequence (a b c : Nat) :
    (earlier.drop 5 = ["זכור","לטוב","וכו':","מאי","טעמא","דרבנן"] ∧ later.drop 2 = ["מרווח","לתרעא:"]) ∧
    (rate1883 (rate1883 a b) c = rate1883 (rate1883 a c) b ∧ rate1883 (rate1883 a b) c ≤ rate1883 a b) := by
  refine ⟨by decide, ?_⟩
  unfold rate1883
  omega

end Talmud.TheMarketRateAtThePageBreak
