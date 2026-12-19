import VerifiedTalmud.Catalog
/-! 36b:16. Not baked. Shammai. -/
namespace Talmud.ThickBreadOnPesach
open Catalog

def words : List String := ["ת\"ר", "אין", "אופין", "פת", "עבה", "(ביום", "טוב)", "בפסח", "דברי", "בית", "שמאי"]

abbrev bake4963 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 4 = ["אין", "אופין", "פת", "עבה"]) ∧
    (bake4963 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["בפסח", "דברי", "בית", "שמאי"]) ∧
    (bake4963 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThickBreadOnPesach
