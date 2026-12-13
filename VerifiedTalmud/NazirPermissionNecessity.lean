import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 41a:3-4. Rabbi Eliezer’s derivation faces the alternative that the text grants permission without necessity.
MODEL: Compare the strong reading requiring the specified method with the permissive alternative in the combined case. Model allowed choices only.
-/
namespace Talmud.NazirPermissionNecessity
open Catalog

def test (v : Person) (specified alternative : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ specified ∧ ¬alternative

theorem criterion (s a : Prop) :
    (s ∧ ¬test «rabbi-eliezer-b-hyrcanus» s a) ↔ s ∧ a := by
  simp [test] at * <;> grind

theorem boundary (s a : Prop) (h : s ∨ a) :
    (¬test «rabbi-eliezer-b-hyrcanus» s a ↔ a) ∧ (¬a → s) := by
  simp [test] at * <;> grind

end Talmud.NazirPermissionNecessity
