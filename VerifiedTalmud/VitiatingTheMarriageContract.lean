import VerifiedTalmud.Catalog
/-! 54b:11. Three cases. Vitiating, claiming and transgressing. -/
namespace Talmud.VitiatingTheMarriageContract
open Catalog

def words : List String := ["ולפוגמת", "לתובעת", "ולעוברת", "על", "דת"]

abbrev differences2676 : List String := ["vitiates","claims","transgresses"]

theorem textualCase  :
    ((words.drop 0).take 1 = ["ולפוגמת"]) ∧
    (differences2676.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["לתובעת", "ולעוברת", "על", "דת"]) ∧
    (differences2676.getLast? = some "transgresses") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VitiatingTheMarriageContract
