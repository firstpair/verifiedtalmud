import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:3:11. Eleazar suggests a Hebrew servant in the borrowed cow case. Yoḥanan allows a Canaanite servant with the cow coming independently.
MODEL: Compare defeaters of the attempted inference to agency. Do not rely on the disputed negation in the earlier gift clause.
-/
namespace Talmud.CowAgencyAlternatives
open Catalog

def test (v : Person) (hebrew independent : Prop) := v=«rabbi-elazar-b-pedat» ∧ hebrew ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬hebrew ∧ independent

theorem criterion (h i : Prop) :
    ¬test «rabbi-elazar-b-pedat» h i ∧ ¬test «rabbi-yochanan-b-napacha» h i ↔ ¬h ∧ ¬i := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (h i : Prop) :
    (test «rabbi-elazar-b-pedat» h i ∨ test «rabbi-yochanan-b-napacha» h i) ↔ h ∨ i := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CowAgencyAlternatives
