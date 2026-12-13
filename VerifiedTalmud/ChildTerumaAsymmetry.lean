import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:5:1. The Mishnah contrasts pregnancy with a child’s power to confer access to teruma.
MODEL: Use the two parentage directions with otherwise qualifying conditions. For the priest’s daughter compare no continuing pregnancy with pregnancy before birth. For the other mother compare both stages with live birth. Treat a surviving child of the Israelite father as continuing the pregnancy’s bar by assumption.
-/
namespace Talmud.ChildTerumaAsymmetry
open Catalog

def test (p c b : Prop) := (p ∧ ¬c ∧ ¬b) ∨ (¬p ∧ b)

theorem criterion (c : Prop) :
    (¬test True c False ∧ ¬test False c False) ↔ c := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    (test p False False ↔ ¬test p False True) ∧ ¬test p True False := by
  simp [test] at * <;> grind

end Talmud.ChildTerumaAsymmetry
