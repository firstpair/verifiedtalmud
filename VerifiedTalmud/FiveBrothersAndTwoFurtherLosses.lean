import VerifiedTalmud.Catalog
/-! 26b:1. After the first two deaths, count additional deaths among the three survivors. The text declines to anticipate two further losses. Allow at most one further death in the short interval. This is a bound on the cases considered, not a probability estimate. -/
namespace Talmud.FiveBrothersAndTwoFurtherLosses
open Catalog

def words : List String := ["חמשה", "נמי", "למיתה", "דתרי", "לא", "חיישינן"]

abbrev remaining (brothers later : Nat) := brothers - 2 - later

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["חמשה", "נמי", "למיתה", "דתרי", "לא", "חיישינן"]) ∧
    (remaining 5 n = 1 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (n : Nat) :
    ((words.drop 2).take 4 = ["למיתה", "דתרי", "לא", "חיישינן"]) ∧
    (n ≤ 1 → remaining 5 n ≥ 2 ∧ remaining 5 n = remaining 4 n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.FiveBrothersAndTwoFurtherLosses
