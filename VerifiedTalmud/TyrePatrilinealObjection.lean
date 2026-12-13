import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:12:13. Rabbi Haggai contests Jacob of Kefar Naboraia’s appeal to paternal houses in the Tyre case.
MODEL: Compare a paternal qualification argument with a reading that requires maternal eligibility. Hold every unrelated Sabbath condition fixed. Do not assert that the paired tests exhaust lineage law.
-/
namespace Talmud.TyrePatrilinealObjection
open Catalog

def test (v : Person) (u p m : Prop) := v=«rabbi-haggai» ∧ ((u ∧ m) ∨ (¬u ∧ p))

theorem criterion (p m : Prop) :
    test «rabbi-haggai» False p m ∧ ¬test «rabbi-haggai» True p m ↔ p ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    (test «rabbi-haggai» True p False ↔ test «rabbi-haggai» False p False) ∧ ¬test «rabbi-haggai» True p False ↔ ¬p := by
  simp [test] at * <;> grind

end Talmud.TyrePatrilinealObjection
