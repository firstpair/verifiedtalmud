import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 140b:23. Rav Hisda’s reported division between ground and vessel troughs is corrected because of leveling depressions.
MODEL: Compare initial and corrected readings for permissive and restrictive parties. Test only this act on the two trough types.
-/
namespace Talmud.TroughRevisionComparison
open Catalog

def test (v : Person) (g p i : Prop) := v=«rav-chisda» ∧ ((i ∧ (¬g ∨ p) ∨ ¬i ∧ ¬g ∧ p))

theorem criterion (g p : Prop) :
    (test «rav-chisda» g p True ∧ ¬test «rav-chisda» g p False) ↔ (g ↔ p) := by
  simp [test] at * <;> grind

theorem boundary (g i : Prop) :
    (test «rav-chisda» g True i ∧ ¬test «rav-chisda» g False i) ↔ (g ↔ i) := by
  simp [test] at * <;> grind

end Talmud.TroughRevisionComparison
