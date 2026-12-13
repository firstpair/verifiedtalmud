import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:6:1. Akiva applies burden impurity to the debris of the adjoining structure.
MODEL: Split the identified debris into stone, wood and dust. Consider burden alone and assume each flag already meets any separate quantity conditions.
-/
namespace Talmud.DebrisLoadTransfer
open Catalog

def test (v : Person) (stone wood dust : Prop) := v=«rabbi-akiva» ∧ (stone ∨ wood ∨ dust)

theorem criterion (s w d : Prop) :
    test «rabbi-akiva» s w d ∧ ¬test «rabbi-akiva» False w d ↔ s ∧ ¬w ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (s w d : Prop) :
    test «rabbi-akiva» s w d ↔ test «rabbi-akiva» (s ∨ w) False d := by
  simp [test] at * <;> grind

end Talmud.DebrisLoadTransfer
