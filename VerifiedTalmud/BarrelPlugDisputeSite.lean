import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146a:10. Rav Huna and Rav Hisda locate the disagreement on the plug differently.
MODEL: Use top versus side and permissive versus restrictive participants in the underlying dispute. Exclude the body of the barrel.
-/
namespace Talmud.BarrelPlugDisputeSite
open Catalog

def test (v : Person) (t p : Prop) := v=«rav-huna» ∧ t ∧ p ∨ v=«rav-chisda» ∧ (t ∨ p)

theorem criterion (t p : Prop) :
    (test «rav-chisda» t p ∧ ¬test «rav-huna» t p) ↔ ¬(t ↔ p) := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (t : Prop) :
    (test «rav-huna» t True ∧ ¬test «rav-huna» t False ↔ t) ∧ (test «rav-chisda» t True ∧ ¬test «rav-chisda» t False ↔ ¬t) := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.BarrelPlugDisputeSite
