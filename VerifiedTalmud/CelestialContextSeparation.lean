import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 91b:10-11. Rav Hisda juxtaposes opposed descriptions of the luminaries and the discussion adapts the answer to Shmuel.
MODEL: Assume a single brightness classification per context. Use e for different eras, c for different camps and s for imposing Shmuel’s limit on change. Compare only the two offered grounds of separation.
-/
namespace Talmud.CelestialContextSeparation
open Catalog

def test (v w : Person) (s e c : Prop) := v=«rav-chisda» ∧ w=«shmuel-(amora)» ∧ ((¬s ∧ e) ∨ c)

theorem criterion (e c : Prop) :
    test «rav-chisda» «shmuel-(amora)» False e c ∧ ¬test «rav-chisda» «shmuel-(amora)» True e c ↔ e ∧ ¬c := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s e c : Prop) (h : test «rav-chisda» «shmuel-(amora)» s e c) :
    test «rav-chisda» «shmuel-(amora)» (¬s) e c ↔ c := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

end Talmud.CelestialContextSeparation
