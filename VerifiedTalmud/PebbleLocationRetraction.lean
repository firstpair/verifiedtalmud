import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 19a:18-20. Rabbi Yirmeya’s objection brings out Rabbi Zeira’s retraction concerning public origin and private damage.
MODEL: Compare liability requiring both relevant sites private with testing the place of damage alone. The specific comparison is confined to the indirect damage in the passage.
-/
namespace Talmud.PebbleLocationRetraction
open Catalog

def test (v w : Person) (o d r : Prop) := v=«rabbi-yirmeyah» ∧ w=«rav-zera» ∧ (d ∧ (r ∨ o))

theorem criterion (o d : Prop) :
    test «rabbi-yirmeyah» «rav-zera» o d True ∧ ¬test «rabbi-yirmeyah» «rav-zera» o d False ↔ ¬o ∧ d := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

theorem boundary (d r : Prop) :
    test «rabbi-yirmeyah» «rav-zera» True d r ∧ ¬test «rabbi-yirmeyah» «rav-zera» False d r ↔ d ∧ ¬r := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

end Talmud.PebbleLocationRetraction
