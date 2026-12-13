import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 53a:6-7. Rabbi Elazar son of Rabbi Shimon restricts the animal case to the corner where Rabbi permits the upper region.
MODEL: Fix upper placement and compare only bird and animal cases.
-/
namespace Talmud.CornerRestriction
open Catalog

def test (v : Person) (a c : Prop) := v=«rabi» ∨ v=«rabbi-elazar-b-shimon» ∧ (¬a ∨ c)

theorem criterion (a c : Prop) :
    test «rabi» a c ∧ ¬test «rabbi-elazar-b-shimon» a c ↔ a ∧ ¬c := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (a c : Prop) :
    test «rabbi-elazar-b-shimon» a c ∧ test «rabbi-elazar-b-shimon» (¬a) c ↔ c := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.CornerRestriction
