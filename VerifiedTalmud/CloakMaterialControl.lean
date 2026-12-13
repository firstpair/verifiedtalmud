import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 40b:5-6. Rava reports the rule of the main material in agreement with Rabbi Zeira, in contrast to following the corners.
MODEL: For cloth versus leather let the flag select the corner test instead of the body test. Common-material cases are the natural extension of both tests.
-/
namespace Talmud.CloakMaterialControl
open Catalog

def test (v w : Person) (b c k : Prop) := v=«rava» ∧ w=«rav-zera» ∧ ((¬k ∧ b ∨ k ∧ c))

theorem criterion (b c : Prop) :
    (test «rava» «rav-zera» b c False ↔ test «rava» «rav-zera» b c True) ↔ (b ↔ c) := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

theorem boundary (b c k : Prop) :
    (test «rava» «rav-zera» b c k ↔ test «rava» «rav-zera» c b (¬k)) ∧ (test «rava» «rav-zera» b c k ↔ ¬test «rava» «rav-zera» (¬b) (¬c) k) := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

end Talmud.CloakMaterialControl
