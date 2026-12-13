import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 74a:5. The reconciliation locates Rav Ashi’s exemption in a basket or plate and the competing liability report in sieve use.
MODEL: Test compatibility of an exemption report and a liability report given their respective utensil classes. Exemption is not permission.
-/
namespace Talmud.TwoFoodUtensils
open Catalog

def test (v : Person) (a b : Prop) := v=«rav-ashi» ∧ (¬a ∧ b)

theorem criterion (a b : Prop) (h : test «rav-ashi» a b) :
    ¬test «rav-ashi» b a ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rav-ashi» a b ∨ test «rav-ashi» b a ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.TwoFoodUtensils
