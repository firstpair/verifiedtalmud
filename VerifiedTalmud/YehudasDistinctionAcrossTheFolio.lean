import VerifiedTalmud.Catalog
/-! 23a:1. The aromatic spices may be placed on hot earthenware in his account. The coal clause occurs on the previous page. Rav Yehuda distinguishes the two surfaces. The subsequent objection about creating scent is a separate opinion. -/
namespace Talmud.YehudasDistinctionAcrossTheFolio
open Catalog

def words : List String := ["על", "גבי", "חרס", "מותר"]

abbrev surfaces551 (shard : Bool) := if shard then ("earthenware",true) else ("coal",false)

theorem textualCase  :
    ((words.drop 0).take 4 = ["על", "גבי", "חרס", "מותר"]) ∧
    (surfaces551 true = ("earthenware",true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 4 = ["על", "גבי", "חרס", "מותר"]) ∧
    ((surfaces551 s).2 ≠ (surfaces551 (!s)).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YehudasDistinctionAcrossTheFolio
