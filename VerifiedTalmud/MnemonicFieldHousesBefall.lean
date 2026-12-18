import VerifiedTalmud.Catalog
/-! 103a:10. By the field. Three. -/
namespace Talmud.MnemonicFieldHousesBefall
open Catalog

def words : List String := ["(סימן", "על", "שדה", "בתים", "לא", "תאונה)"]

abbrev keys2612 : List String := ["field","houses","shall not befall"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["(סימן", "על", "שדה"]) ∧
    (keys2612.head? = some "field") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["בתים", "לא", "תאונה)"]) ∧
    (keys2612.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicFieldHousesBefall
