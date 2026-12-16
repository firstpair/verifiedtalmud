import VerifiedTalmud.Catalog
/-! 120a:7. Food beyond the allowance is rescued for the helpers themselves. Clothing remains usable by the owner throughout the day. Fix the stated three-meal allowance. No positive addition can still be charged to that same allowance. -/
namespace Talmud.ForYourselvesAndWithMe
open Catalog

def words : List String := ["ולהיכן", "מצילין", "כו':", "מ\"ש", "הכא", "דקתני", "לכם", "ומ\"ש", "הכא", "דקתני", "עמי", "אמרי", "גבי", "מזונות", "קתני", "לכם", "משום", "דלא", "קא", "חזו", "אלא", "מזון", "ג'", "סעודות", "אבל", "גבי", "לבושים", "קתני", "עמי", "משום", "דקחזי", "ליה", "לכולי", "יומא:"]

abbrev rescue257 (food : Bool) := if food then "לכם" else "עמי"
abbrev additional257 (saved extra : Nat) := saved + extra ≤ 3

theorem textualCase  :
    ((words.drop 12).take 4 = ["גבי", "מזונות", "קתני", "לכם"] ∧
     (words.drop 25).take 4 = ["גבי", "לבושים", "קתני", "עמי"]) ∧
    (rescue257 true = "לכם" ∧ rescue257 false = "עמי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Nat) :
    ((words.drop 21).take 3 = ["מזון", "ג'", "סעודות"]) ∧
    (additional257 3 x ↔ x = 0) := by
  refine ⟨by decide, ?_⟩
  unfold additional257
  omega

end Talmud.ForYourselvesAndWithMe
