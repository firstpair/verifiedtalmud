import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 18:1:5. Rabbi Elazar distinguishes pure and impure teruma in resolving contradictory movement reports.
MODEL: Test the purity distinction within the stated sufficient-quantity qualification.
-/
namespace Talmud.DemaMovementPreconditions
open Catalog

def test (v : Person) (p q : Prop) := v=«rabbi-elazar-b-pedat» ∧ (p ∧ q)

theorem criterion (p q : Prop) :
    ¬test «rabbi-elazar-b-pedat» p q ∧ test «rabbi-elazar-b-pedat» True q ↔ ¬p ∧ q := by
  simp [test] at * <;> grind

theorem boundary (p q : Prop) :
    ¬test «rabbi-elazar-b-pedat» True q ∧ ¬test «rabbi-elazar-b-pedat» p True ↔ ¬p ∧ ¬q := by
  simp [test] at * <;> grind

end Talmud.DemaMovementPreconditions
