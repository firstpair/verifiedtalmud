import VerifiedTalmud.Catalog
/-! 75a:4. The flag says whether the last rinsing is counted. One counts the last rinsing. -/
namespace Talmud.CountingTheLastRinsing
open Catalog

def words : List String := ["ולא", "פליגי", "מר", "קא", "חשיב", "מיא", "בתראי", "ומר", "לא", "קחשיב", "מיא", "בתראי"]

abbrev rinsings2717 (countLast : Bool) : Nat := if countLast then 3 else 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולא", "פליגי"]) ∧
    (rinsings2717 true = rinsings2717 false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 10 = ["מר", "קא", "חשיב", "מיא", "בתראי", "ומר", "לא", "קחשיב", "מיא", "בתראי"]) ∧
    (rinsings2717 true = 3 ∧ rinsings2717 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingTheLastRinsing
