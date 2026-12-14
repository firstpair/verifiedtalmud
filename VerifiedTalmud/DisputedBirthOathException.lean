import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 100b:21-22. Rabbah bar Rav Huna extends Sumakhos to competing certainties but the reply preserves Torah oaths.
MODEL: Compare division under uncertainty only with division even on conflicting certain claims. A Torah oath excludes either route.
-/
namespace Talmud.DisputedBirthOathException
open Catalog

def test (v w : Person) (c o u : Prop) := v=«rabbah-b-rav-huna» ∧ w=«sumkhos» ∧ (¬o ∧ (¬c ∨ u))

theorem criterion (c o : Prop) :
    test «rabbah-b-rav-huna» «sumkhos» c o True ∧ ¬test «rabbah-b-rav-huna» «sumkhos» c o False ↔ c ∧ ¬o := by
  simp [test,«rabbah-b-rav-huna»,«sumkhos»] at * <;> grind

theorem boundary (c o : Prop) :
    ¬test «rabbah-b-rav-huna» «sumkhos» c o True ∧ ¬test «rabbah-b-rav-huna» «sumkhos» c o False ↔ o := by
  simp [test,«rabbah-b-rav-huna»,«sumkhos»] at * <;> grind

end Talmud.DisputedBirthOathException
