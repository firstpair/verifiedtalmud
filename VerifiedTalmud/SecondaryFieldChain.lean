import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 12b:12. Rabbi Eliezer allows a field with derivative impurity to create another such field.
MODEL: Consider two successive otherwise effective transfers from the original field. Test the second field under the permissive and restrictive rules.
-/
namespace Talmud.SecondaryFieldChain
open Catalog

def test (v : Person) (r a b : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (r ∧ a ∧ b)

theorem criterion (a b : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True a b ∧ ¬test «rabbi-eliezer-b-hyrcanus» False a b ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (r a : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» r a True ↔ test «rabbi-eliezer-b-hyrcanus» r a False) ↔ ¬r ∨ ¬a := by
  simp [test] at * <;> grind

end Talmud.SecondaryFieldChain
