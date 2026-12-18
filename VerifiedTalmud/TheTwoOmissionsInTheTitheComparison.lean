import VerifiedTalmud.Catalog
/-! 74a:1. Restrict the comparison to the six agricultural years before the Sabbatical year. The aligned text assigns years one, two, four and five to second tithe. Use the first year as a witness. True represents second tithe and false either teruma or first fruits. The passage identifies two omissions from an earlier comparison. -/
namespace Talmud.TheTwoOmissionsInTheTitheComparison
open Catalog

def words : List String := ["ונוהגין", "בשאר", "שני", "שבוע", "ואין", "להם", "פדיון", "מה", "שאין", "כן", "במעשר", "ש\"מ"]

abbrev tithe1608 := [1,2,4,5]
abbrev omitted1608 := [1,2,3,4,5,6].filter (fun y => !tithe1608.contains y)
abbrev redeem1608 (secondTithe : Bool) := secondTithe

theorem textualCase  :
    ((words.drop 0).take 4 = ["ונוהגין", "בשאר", "שני", "שבוע"]) ∧
    (omitted1608 = [3,6]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["ואין", "להם", "פדיון", "מה", "שאין", "כן", "במעשר", "ש\"מ"]) ∧
    (1 ∈ tithe1608 ∧ redeem1608 true ≠ redeem1608 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoOmissionsInTheTitheComparison
