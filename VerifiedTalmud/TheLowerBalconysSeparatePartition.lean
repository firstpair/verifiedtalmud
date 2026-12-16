import VerifiedTalmud.Catalog
/-! 88a:14–15. If the prior partnership persisted unchanged it would still restrict use. Model the objection by leaving the withdrawal signal absent. The lower residents signal withdrawal by making their own partition. This removes the particular impediment that depended on prior participation. -/
namespace Talmud.TheLowerBalconysSeparatePartition
open Catalog

def paragraph14 : List String := ["אי", "הכי", "כי", "עשו", "לתחתונה", "נמי"]
def paragraph15 : List String := ["כיון", "דעשו", "לתחתונה", "גלוי", "גלי", "דעתה", "דאנא", "בהדך", "לא", "ניחא", "לי:"]

def words : List String := paragraph14 ++ paragraph15
abbrev shared124 (initial separate : Bool) := initial && !separate

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "הכי", "כי", "עשו", "לתחתונה", "נמי"]) ∧
    (shared124 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 6).take 6 = ["כיון", "דעשו", "לתחתונה", "גלוי", "גלי", "דעתה"] ∧
     (words.drop 12).take 5 = ["דאנא", "בהדך", "לא", "ניחא", "לי:"]) ∧
    (shared124 i false ≠ shared124 i true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheLowerBalconysSeparatePartition
