import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 32b:8. Eleazar bar Yose includes a formerly walled settlement even without a current wall.
MODEL: Contrast the historical ground with a present-only test. Limit the comparison to settlements already eligible in all other respects.
-/
namespace Talmud.FormerWallContinuity
open Catalog

def test (v : Person) (historical prior present : Prop) := v=«rabbi-elazar-b-yose» ∧ (present ∨ historical ∧ prior)

theorem criterion (p r : Prop) :
    test «rabbi-elazar-b-yose» True p r ∧ ¬test «rabbi-elazar-b-yose» False p r ↔ p ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (p r : Prop) :
    test «rabbi-elazar-b-yose» True p r ∧ ¬test «rabbi-elazar-b-yose» True p False ↔ ¬p ∧ r := by
  simp [test] at * <;> grind

end Talmud.FormerWallContinuity
