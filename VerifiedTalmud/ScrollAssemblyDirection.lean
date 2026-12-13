import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 3:1:10. Rabbi Yirmeyah transmits equal sanctity for a Torah and its separate books with permission to assemble but no permission to split.
MODEL: Represent only these two forms. Permit unchanged states for bookkeeping, and test sequences of permitted transformations without drawing conclusions about public reading.
-/
namespace Talmud.ScrollAssemblyDirection
open Catalog

def test (v : Person) (wholeBefore wholeAfter : Prop) := v=«rabbi-yirmeyah» ∧ (wholeBefore → wholeAfter)

theorem criterion (a b c : Prop) (h : test «rabbi-yirmeyah» a b) (k : test «rabbi-yirmeyah» b c) :
    test «rabbi-yirmeyah» a c ∧ (a → b ∧ c) := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rabbi-yirmeyah» a b) (k : test «rabbi-yirmeyah» b c) (r : test «rabbi-yirmeyah» c a) :
    (a ↔ b) ∧ (b ↔ c) := by
  simp [test] at * <;> grind

end Talmud.ScrollAssemblyDirection
