import VerifiedTalmud.Catalog
/-! 41b:15. Assume a uniform whole number of dinars per kav for this comparison. The paragraph states a claim and a reply without settling valuation. Use truncated subtraction for the outstanding debt and leave any excess or factual dispute outside the calculation. -/
namespace Talmud.SixHundredDinarsAndOneHundredKav
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "הב", "לי", "שית", "מאה", "זוזי", "דמסיקנא", "בך", "א\"ל", "ולא", "פרעתיך", "מאה", "קבי"]

abbrev credited (rate : Nat) := 100 * rate
abbrev balance (rate : Nat) := 600 - credited rate

theorem textualCase (r : Nat) :
    ((words.drop 4).take 7 = ["הב", "לי", "שית", "מאה", "זוזי", "דמסיקנא", "בך"] ∧
     (words.drop 12).take 4 = ["ולא", "פרעתיך", "מאה", "קבי"]) ∧
    (credited r = 600 ↔ r = 6) := by
  refine ⟨by decide, ?_⟩
  unfold credited
  omega

theorem consequence (r : Nat) :
    ((words.drop 6).take 3 = ["שית", "מאה", "זוזי"] ∧
     (words.drop 14).take 2 = ["מאה", "קבי"]) ∧
    (0 < balance r ↔ r < 6) := by
  refine ⟨by decide, ?_⟩
  unfold balance credited
  omega

end Talmud.SixHundredDinarsAndOneHundredKav
