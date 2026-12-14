import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 32b:14. Rav Ashi separates permanent construction from a rabbinic restriction on temporary building.
MODEL: Hold absence of a tent fixed. Dignity denotes the particular dispensation here and does not override the primary prohibition.
-/
namespace Talmud.BenchDignityException
open Catalog

def test (v : Person) (p d : Prop) := v=«rav-ashi» ∧ (p ∨ (¬p ∧ ¬d))

theorem criterion (p : Prop) :
    test «rav-ashi» p False ∧ ¬test «rav-ashi» p True ↔ ¬p := by
  simp [test] at * <;> grind

theorem boundary (p d : Prop) :
    (test «rav-ashi» p d ↔ test «rav-ashi» (¬p) d) ↔ ¬d := by
  simp [test] at * <;> grind

end Talmud.BenchDignityException
