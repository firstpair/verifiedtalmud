import VerifiedTalmud.Catalog
/-! 51b:1. No. No. -/
namespace Talmud.DoesNotTakeAndReturn
open Catalog

def words : List String := ["אינו", "נוטל", "ומחזיר."]

abbrev returns3763 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אינו", "נוטל"]) ∧
    (returns3763 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["ומחזיר."]) ∧
    (returns3763 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoesNotTakeAndReturn
