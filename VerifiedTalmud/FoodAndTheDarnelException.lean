import VerifiedTalmud.Catalog
/-! 2:3:4. Read the short inference with the same-kind rule and the nonfood exception in paragraph 1. Test effectiveness after separation separately from the preferred choice. Keep the separate restriction on unlike kinds. Vary only whether the item counts as food. -/
namespace Talmud.FoodAndTheDarnelException
open Catalog

def words : List String := ["הָא", "דָבָר", "שֶׁהוּא", "אוֹכֶל", "מוּתָּר."]

abbrev survives1829 (sameKind edible : Bool) := sameKind && edible
abbrev preferred1829 (sameKind edible inferior : Bool) := sameKind && edible && !inferior

theorem textualCase (s e i : Bool) :
    ((words.drop 0).take 5 = ["הָא", "דָבָר", "שֶׁהוּא", "אוֹכֶל", "מוּתָּר."]) ∧
    ((survives1829 s e = true ∧ preferred1829 s e i = false) ↔ s = true ∧ e = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> cases i <;> decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 5 = ["הָא", "דָבָר", "שֶׁהוּא", "אוֹכֶל", "מוּתָּר."]) ∧
    (survives1829 s true ≠ survives1829 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FoodAndTheDarnelException
