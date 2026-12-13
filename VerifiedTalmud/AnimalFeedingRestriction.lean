import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 38a:17. Rabbi Eliezer distinguishes feeding an impure animal from feeding a pure one. The preceding rule bars both but allows supporting the family.
MODEL: Test a package of proposed aid by whether it contains either type of animal feeding. Family support is held constant.
-/
namespace Talmud.AnimalFeedingRestriction
open Catalog

def test (v : Person) (pure impure narrow : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ¬pure ∧ (narrow → ¬impure)

theorem criterion (p i : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p i False ∧ ¬test «rabbi-eliezer-b-hyrcanus» p i True ↔ ¬p ∧ i := by
  simp [test] at * <;> grind

theorem boundary (p i : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p i True ↔ test «rabbi-eliezer-b-hyrcanus» p i False ∧ test «rabbi-eliezer-b-hyrcanus» i p False := by
  simp [test] at * <;> grind

end Talmud.AnimalFeedingRestriction
