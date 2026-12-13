import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 36b:14-17. Rava’s pepper and ginger statements are reconciled by distinguishing moist and dry forms.
MODEL: Within the two reconciliations test a food-status flag shared by both rulings. Do not infer identical blessings.
-/
namespace Talmud.PepperGingerMoisture
open Catalog

def test (v : Person) (p g f : Prop) := v=«rava» ∧ ((p ↔ f) ∧ (g ↔ f))

theorem criterion (p g : Prop) :
    test «rava» p g False ∨ test «rava» p g True ↔ (p ↔ g) := by
  simp [test] at * <;> grind

theorem boundary (p g f : Prop) (h : test «rava» p g f) :
    ¬test «rava» (¬p) g f ∧ test «rava» (¬p) (¬g) (¬f) := by
  simp [test] at * <;> grind

end Talmud.PepperGingerMoisture
