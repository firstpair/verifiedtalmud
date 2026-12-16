import VerifiedTalmud.Catalog
/-! 104a:11. Take the beginning of the relevant interval as zero. The text gives twenty-five years without a calendar date here. Counting completed years avoids deciding the status of a claim delivered at the exact legal boundary. -/
namespace Talmud.TwentyFiveYearsForTheHeirs
open Catalog

def words : List String := ["מתה", "יורשיה", "מזכירין", "כתובתה", "עד", "עשרים", "וחמש", "שנים:"]

abbrev balance430 (years : Nat) := 25 - years

theorem textualCase (t : Nat) :
    ((words.drop 0).take 8 = ["מתה", "יורשיה", "מזכירין", "כתובתה", "עד", "עשרים", "וחמש", "שנים:"]) ∧
    (t ≤ 25 → t + balance430 t = 25) := by
  refine ⟨by decide, ?_⟩
  unfold balance430
  omega

theorem consequence (t : Nat) :
    ((words.drop 4).take 4 = ["עד", "עשרים", "וחמש", "שנים:"]) ∧
    (balance430 t = 0 ↔ 25 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold balance430
  omega

end Talmud.TwentyFiveYearsForTheHeirs
