import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 109b:11. Rav Yehuda specifies two directions and an additional step. Rabbi Elazar’s instruction is read more narrowly.
MODEL: Compare sufficient sets of steps in the passage. One direction counts as the minimal action for this model.
-/
namespace Talmud.PreparationContrast
open Catalog

def test (v : Person) (x y extra : Prop) := (x ∨ y) ∧ (v=«rabbi-elazar-b-pedat» ∨ (x ∧ y ∧ extra))

theorem gap (x y e : Prop) :
    (test «rabbi-elazar-b-pedat» x y e ∧ ¬test «rav-yehudah-b-yechezkel» x y e) ↔ (x ∨ y) ∧ (¬x ∨ ¬y ∨ ¬e) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem repair (x y e : Prop) :
    (test «rav-yehudah-b-yechezkel» x y True ∧ ¬test «rav-yehudah-b-yechezkel» x y e) ↔ x ∧ y ∧ ¬e := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.PreparationContrast
