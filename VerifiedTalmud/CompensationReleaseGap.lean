import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 20a:6-7. Rava answers Abaye by distinguishing release alone from compensated release.
MODEL: Model the weaker reading as barring uncompensated release in the injury case, the supplemented reading as barring release on that ground altogether. Do not adjudicate the independent debt.
-/
namespace Talmud.CompensationReleaseGap
open Catalog

def test (v w : Person) (s r c : Prop) := v=«rava» ∧ w=«abaye» ∧ ((r → c) ∧ (s → ¬r))

theorem criterion (r c : Prop) :
    test «rava» «abaye» False r c ∧ ¬test «rava» «abaye» True r c ↔ r ∧ c := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (s r : Prop) :
    (test «rava» «abaye» s r True ↔ test «rava» «abaye» s r False) ↔ s ∨ ¬r := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.CompensationReleaseGap
