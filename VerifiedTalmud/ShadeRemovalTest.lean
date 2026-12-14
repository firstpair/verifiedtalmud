import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 2a:9-11. Rabbi Zeira replies to Abaye by removing external shade in thought.
MODEL: Model the twenty-cubit rule with external shadow independent of the roof’s own ability. Compare shade present with the external source removed.
-/
namespace Talmud.ShadeRemovalTest
open Catalog

def test (v w : Person) (e : Prop) (h : Nat) := v=«rav-zera» ∧ w=«abaye» ∧ (e ∨ h≤20)

theorem criterion (e : Prop) (h : Nat) :
    test «rav-zera» «abaye» e h ∧ ¬test «rav-zera» «abaye» False h ↔ e ∧ 20<h := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

theorem boundary (h k : Nat) (p : test «rav-zera» «abaye» False h) :
    test «rav-zera» «abaye» False (h+k) ↔ k≤20-h := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

end Talmud.ShadeRemovalTest
