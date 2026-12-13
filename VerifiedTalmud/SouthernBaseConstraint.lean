import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 61a:13-14. The discussion explains why the east is available for waving while the meal offering requires a corner with a base.
MODEL: Restrict the comparison to the two southern corners. The southeast has no base. Treat the western base as available and isolate this single constraint.
-/
namespace Talmud.SouthernBaseConstraint
open Catalog

def test (meal east : Prop) := meal → ¬east

theorem criterion (m e : Prop) :
    test m e ∧ ¬test m (¬e) ↔ m ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (m e : Prop) (h : ¬test m e) :
    test (¬m) e ∧ test m (¬e) ∧ e := by
  simp [test] at * <;> grind

end Talmud.SouthernBaseConstraint
