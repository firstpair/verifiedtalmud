import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 22b:6-7. Rava’s two failed lamp cases are each answered by an appearance objection.
MODEL: Test recognition together with either proper lighting or proper placement. Treat appearance as an independent requirement in both candidate explanations.
-/
namespace Talmud.LampAppearanceUnderdetermination
open Catalog

def test (v : Person) (r l p a : Prop) := v=«rava» ∧ (r ∧ (a ∧ l ∨ ¬a ∧ p))

theorem criterion (r l p : Prop) :
    ¬test «rava» r l p True ∧ ¬test «rava» r l p False ↔ ¬r ∨ ¬l ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (r l p : Prop) :
    (test «rava» r l p True ↔ ¬test «rava» r l p False) ↔ r ∧ (l ↔ ¬p) := by
  simp [test] at * <;> grind

end Talmud.LampAppearanceUnderdetermination
