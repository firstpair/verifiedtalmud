import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 7:3:2. Rabbi Shimon ben Elazar distinguishes ordinary covering uses of a material and its derivative.
MODEL: Test whether a vow naming one reaches the other in the three stated use patterns. The final flag selects a derivative-naming vow.
-/
namespace Talmud.MaterialDerivativeVow
open Catalog

def test (v : Person) (m d x : Prop) := v=«rabbi-shimon-b-elazar» ∧ ((x ∧ m ∧ ¬d) ∨ (¬x ∧ ¬m ∧ d))

theorem criterion (m d : Prop) (h : m ∨ d) :
    (¬test «rabbi-shimon-b-elazar» m d True ∧ ¬test «rabbi-shimon-b-elazar» m d False) ↔ m ∧ d := by
  simp [test] at * <;> grind

theorem boundary (m d : Prop) :
    (test «rabbi-shimon-b-elazar» m d True ∨ test «rabbi-shimon-b-elazar» m d False) ↔ (m ↔ ¬d) := by
  simp [test] at * <;> grind

end Talmud.MaterialDerivativeVow
