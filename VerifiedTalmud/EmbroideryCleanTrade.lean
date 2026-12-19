import VerifiedTalmud.Catalog
/-! 82b:1. Embroidery needlework. Short entry preceding the tractate closing. -/
namespace Talmud.EmbroideryCleanTrade
open Catalog

def words : List String := ["מחטא", "דתלמיותא"]

abbrev cleanTrade4447 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מחטא", "דתלמיותא"]) ∧
    (cleanTrade4447 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["מחטא", "דתלמיותא"]) ∧
    (cleanTrade4447 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EmbroideryCleanTrade
