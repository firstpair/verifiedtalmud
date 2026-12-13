import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 2:5:9. The discussion locates the disagreement over Rabbi Akiva’s exclusion by ruling out both mixed pairs.
MODEL: Start from at least one convert and discard each mixed case separately. Model case selection, not the ultimate ruling.
-/
namespace Talmud.ConvertPairElimination
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-akiva» ∧ ((a ∨ b) ∧ ¬(a ∧ ¬b) ∧ ¬(¬a ∧ b))

theorem criterion (a b : Prop) :
    test «rabbi-akiva» a b ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : a ∨ b) :
    ¬test «rabbi-akiva» a b ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.ConvertPairElimination
