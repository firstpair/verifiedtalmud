import VerifiedTalmud.Catalog
/-! 6b:1. The four groups on 6a consist of two pairs and two single verses. All six are retained. Grouping changes from four compartments to one parchment in a single compartment. -/
namespace Talmud.OneParchmentForAllTheVerses
open Catalog

def words : List String := ["וכולהו", "כתיבי", "באדרעיה:"]

abbrev head558 := [2,2,1,1]
abbrev arm558 := [head558.sum]

theorem textualCase  :
    ((words.drop 0).take 3 = ["וכולהו", "כתיבי", "באדרעיה:"]) ∧
    (head558.sum = 6 ∧ arm558.sum = head558.sum) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["וכולהו", "כתיבי", "באדרעיה:"]) ∧
    (head558.length = 4 ∧ arm558.length = 1 ∧ arm558 = [6]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneParchmentForAllTheVerses
