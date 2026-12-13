import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 5:4:4. Rabbi Akiva does not require detailing the sin. The passage compares a dispute over detailing vows and describes a concealed gambling qualification.
MODEL: Compare the minimum disclosure for confession with the competing requirement for a vow. No attribution of either vow position to Rabbi Akiva.
-/
namespace Talmud.DetailAnalogy
open Catalog

def test (v : Person) (general detail : Prop) := general ∧ (v=«rabbi-akiva» ∨ detail)

theorem boundary (g d : Prop) :
    (test «rabbi-akiva» g d ∧ ¬(g ∧ d)) ↔ g ∧ ¬d := by
  simp [test] at * <;> grind

theorem indistinguishable (g x y : Prop) (h : test «rabbi-akiva» g x) (k : ¬(x ↔ y)) :
    test «rabbi-akiva» g y ∧ ¬((g ∧ x) ↔ (g ∧ y)) := by
  simp [test] at * <;> grind

end Talmud.DetailAnalogy
