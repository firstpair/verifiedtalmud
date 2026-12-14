import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:4:6. Rabbi Yaakov bar Aha is cited for a relaxation concerning bread and a baker qualification.
MODEL: Reconstruct the two scopes in the discussion for places lacking Jewish bread, without attributing either scope as universal practice. The flag selects the bakery proviso.
-/
namespace Talmud.BakerBreadRelaxation
open Catalog

def test (v : Person) (a b p : Prop) := v=«rabbi-yaakov-b-acha» ∧ (¬a ∧ (p → b))

theorem criterion (a b : Prop) :
    test «rabbi-yaakov-b-acha» a b False ∧ ¬test «rabbi-yaakov-b-acha» a b True ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b p : Prop) (h : test «rabbi-yaakov-b-acha» a b p) :
    test «rabbi-yaakov-b-acha» a (¬b) p ↔ ¬p := by
  simp [test] at * <;> grind

end Talmud.BakerBreadRelaxation
