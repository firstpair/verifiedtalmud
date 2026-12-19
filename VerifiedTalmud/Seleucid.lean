import VerifiedTalmud.Catalog
/-! 31a:1. Seleucid. Seleucid. -/
namespace Talmud.Seleucid
open Catalog

def words : List String := ["סליקוסתא"]

abbrev word3956 : String := "seleucid"

theorem textualCase  :
    ((words.drop 0).take 1 = ["סליקוסתא"]) ∧
    (word3956 = "seleucid") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["סליקוסתא"]) ∧
    (word3956 = "seleucid") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.Seleucid
