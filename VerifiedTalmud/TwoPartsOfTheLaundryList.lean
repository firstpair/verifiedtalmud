import VerifiedTalmud.Catalog
/-! The first flag covers the arrivals and returns in 13b:16. The second covers the two releases in 14a:1. The test is confined to these excerpts. The continuation adds release from ostracism and dissolution of a vow. The earlier groups need not overlap either case. -/
namespace Talmud.TwoPartsOfTheLaundryList
open Catalog

def earlier : List String := ["ואלו", "מכבסין", "במועד", "הבא", "ממדינת", "הים", "ומבית", "השביה", "והיוצא", "מבית", "האסורין"]
def later : List String := ["ומנודה", "שהתירו", "לו", "חכמים", "וכן", "מי", "שנשאל", "לחכם", "והותר"]

abbrev listed1966 (arrival release : Bool) := arrival || release

theorem textualCase (r : Bool) :
    (earlier.take 3 = ["ואלו","מכבסין","במועד"] ∧ earlier.drop 8 = ["והיוצא","מבית","האסורין"]) ∧
    (listed1966 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    (earlier.drop 9 ++ later.take 4 = ["מבית","האסורין","ומנודה","שהתירו","לו","חכמים"]) ∧
    (listed1966 a r ≠ a ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TwoPartsOfTheLaundryList
