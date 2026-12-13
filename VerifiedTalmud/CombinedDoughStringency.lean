import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:2:1. Rabbi Akiva’s recognition of separate challah portions removes a later obligation upon joining.
MODEL: Restrict to two qab separately treated then combined. Model the consequence of recognizing both prior actions.
-/
namespace Talmud.CombinedDoughStringency
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-akiva» ∧ (a ∧ b)

theorem criterion (a b : Prop) :
    ¬test «rabbi-akiva» a b ↔ ¬a ∨ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-akiva» True b ∧ ¬test «rabbi-akiva» a b ↔ b ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.CombinedDoughStringency
