import VerifiedTalmud.Catalog
/-! 27a:1. Complete the conditional on 26b. Including the whole final period carries Rabbi Yehuda’s cutoff to the Rabbis’ sunset. Assume the midpoint precedes sunset. Excluding the final period yields a strictly earlier endpoint. -/
namespace Talmud.InclusiveAfternoonEndpoint
open Catalog

def words : List String := ["היינו", "רבנן"]

abbrev cutoff546 (inclusive : Bool) (mid sunset : Nat) := if inclusive then sunset else mid

theorem textualCase (m s : Nat) :
    ((words.drop 0).take 2 = ["היינו", "רבנן"]) ∧
    (cutoff546 true m s = s) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (m s : Nat) :
    ((words.drop 0).take 2 = ["היינו", "רבנן"]) ∧
    (m < s → cutoff546 false m s < s) := by
  refine ⟨by decide, ?_⟩
  simp [cutoff546]

end Talmud.InclusiveAfternoonEndpoint
