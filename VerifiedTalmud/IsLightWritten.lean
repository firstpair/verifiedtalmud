import VerifiedTalmud.Catalog
/-! 37b:18. Asked. No. -/
namespace Talmud.IsLightWritten
open Catalog

def words : List String := ["מידי", "אור", "כתיב"]

abbrev written4155 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["מידי"]) ∧
    (written4155 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["אור", "כתיב"]) ∧
    (written4155 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsLightWritten
