import VerifiedTalmud.Catalog
/-! 33a:1. Read each similarly through the aligned explanation. The stages refer to positioning, including holding the upper part in place. Restrict the test to the bed and the barrels in the reported parallel. -/
namespace Talmud.FourParallelExamplesOfSupportOrder
open Catalog

def words : List String := ["וכן", "ביעתא", "וכן", "קדרה", "וכן", "פוריא", "וכן", "חביתא"]

inductive Item where | eggs | pot | bed | barrels deriving DecidableEq
inductive Part where | upper | support deriving DecidableEq
abbrev examples := [Item.eggs,.pot,.bed,.barrels]
abbrev order (item : Item) (steps : List Part) := item ∈ examples ∧ steps = [.upper,.support]

theorem textualCase (i : Item) :
    ((words.drop 0).take 8 = ["וכן", "ביעתא", "וכן", "קדרה", "וכן", "פוריא", "וכן", "חביתא"]) ∧
    (examples.Nodup ∧ order i [.upper,.support]) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Item) :
    ((words.drop 4).take 4 = ["וכן", "פוריא", "וכן", "חביתא"]) ∧
    (i ∈ examples.drop 2 → ¬ order i [.support,.upper]) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FourParallelExamplesOfSupportOrder
