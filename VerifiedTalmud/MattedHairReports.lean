import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:3:8. Rav Hisda distributes the two rulings on separating matted hair across strong and weak hair.
MODEL: Take the cited classes as exhaustive and exclusive. A prohibition rules out the healthy class, and permission rules out the weak class. Model these two implications without extending the rule to other grooming.
-/
namespace Talmud.MattedHairReports
open Catalog

def test (v : Person) (h x p : Prop) := v=«rav-chisda» ∧ (¬(h ↔ x) ∧ (p → ¬x) ∧ (¬p → ¬h))

theorem criterion (h x p : Prop) (q : test «rav-chisda» h x p) :
    (h ↔ p) ∧ ¬test «rav-chisda» h x (¬p) := by
  simp [test] at * <;> grind

theorem boundary (h x j k : Prop) (q : test «rav-chisda» h x True) (l : test «rav-chisda» j k False) :
    (h ↔ k) ∧ (j ↔ x) ∧ ¬(h ↔ j) := by
  simp [test] at * <;> grind

end Talmud.MattedHairReports
