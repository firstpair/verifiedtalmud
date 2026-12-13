import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:4:8. Rabbi Yirmeyah initially distinguishes a flask and the reply invokes intended return to an unfinished batch.
MODEL: Compare that initial ground for fixing liability with the proposed exception only where both return and unfinished work obtain.
-/
namespace Talmud.FlaskReturnGround
open Catalog

def test (v : Person) (f r u e : Prop) := v=«rabbi-yirmeyah» ∧ (f ∧ ¬(e ∧ r ∧ u))

theorem criterion (f r u : Prop) :
    test «rabbi-yirmeyah» f r u False ∧ ¬test «rabbi-yirmeyah» f r u True ↔ f ∧ r ∧ u := by
  simp [test] at * <;> grind

theorem boundary (f u : Prop) :
    (test «rabbi-yirmeyah» f True u True ↔ test «rabbi-yirmeyah» f False u True) ↔ ¬f ∨ ¬u := by
  simp [test] at * <;> grind

end Talmud.FlaskReturnGround
