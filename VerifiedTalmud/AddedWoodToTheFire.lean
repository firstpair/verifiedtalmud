import VerifiedTalmud.Catalog
/-! 10b:1. The flag says whether it would have spread anyway. What did he do? -/
namespace Talmud.AddedWoodToTheFire
open Catalog

def words : List String := ["אי", "דבלאו", "איהו", "לא", "אזלא", "פשיטא", "אלא", "דבלאו", "איהו", "אזלא", "מאי", "קא", "עביד"]

abbrev liableAlone2984 (spreadAnyway : Bool) : Bool := !spreadAnyway

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "דבלאו", "איהו", "לא", "אזלא", "פשיטא"]) ∧
    (liableAlone2984 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אלא", "דבלאו", "איהו", "אזלא", "מאי", "קא", "עביד"]) ∧
    (liableAlone2984 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddedWoodToTheFire
