import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 48b:5. The objection to Rabbi Ami’s preliminary ruling appeals to a distinction between perforation and missing material.
MODEL: Test the objection’s assumptions of exhaustive alternatives and avoidance of redundant categories without resolving the objector’s identity.
-/
namespace Talmud.InternalDeficiencyObjection
open Catalog

def test (v : Person) (i e r : Prop) := v=«rabbi-ammi» ∧ ((i ∨ e) ∧ (r → ¬e))

theorem criterion (e r : Prop) :
    test «rabbi-ammi» True e r ∧ ¬test «rabbi-ammi» False e r ↔ ¬e := by
  simp [test] at * <;> grind

theorem boundary (i e : Prop) :
    test «rabbi-ammi» i e False ∧ ¬test «rabbi-ammi» i e True ↔ e := by
  simp [test] at * <;> grind

end Talmud.InternalDeficiencyObjection
