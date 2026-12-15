import VerifiedTalmud.Catalog
/-! 30a:14. Use the aligned example of 200, 100 and 200. The first comparison uses the resale and current values, the second the original and current values. These are valuation bases before prorating the remaining term. If both endpoints exceed the resale price, using the resale price gives a strictly smaller base. -/
namespace Talmud.TheDipBetweenTwoHighPrices
open Catalog

def words : List String := ["מאי", "בינייהו", "דאייקר", "וזל", "ואייקר"]

abbrev bases (first resale current : Nat) := (min resale current, min first current)

theorem textualCase  :
    ((words.drop 2).take 3 = ["דאייקר", "וזל", "ואייקר"]) ∧
    (bases 200 100 200 = (100,200)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f r c : Nat) :
    ((words.drop 0).take 5 = ["מאי", "בינייהו", "דאייקר", "וזל", "ואייקר"]) ∧
    (r < f → r < c → (bases f r c).1 < (bases f r c).2) := by
  refine ⟨by decide, ?_⟩
  simp [bases] <;> omega

end Talmud.TheDipBetweenTwoHighPrices
