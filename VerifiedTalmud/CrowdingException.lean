import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 10b:2-4. One answer infers rejection of the four-cubit mode from falling on an object. Rav Sheshet instead distinguishes crowded locations.
MODEL: Compare the two answers independently in the specified locations. Hold distance fixed.
-/
namespace Talmud.CrowdingException
open Catalog

def test (v : Person) (crowded : Prop) := v=«rav-sheshet» ∧ ¬crowded

theorem residual (c r : Prop) :
    (¬test «rav-sheshet» c ∧ ¬r) ↔ c ∧ ¬r := by
  simp [test] at * <;> grind

theorem swap (c r : Prop) :
    ¬(test «rav-sheshet» c ↔ ¬r) ↔ ¬(c ↔ r) := by
  simp [test] at * <;> grind

end Talmud.CrowdingException
