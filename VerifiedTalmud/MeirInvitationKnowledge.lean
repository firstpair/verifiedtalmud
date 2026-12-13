import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 94a:10. Rabbi Meir objects to pressing a known unwilling diner and multiplying gifts known to be unacceptable.
MODEL: Track both stated grounds separately with i and g indicating pressure and excess gifts and a and b prior knowledge of refusal in the respective cases. This tests only the stated objections.
-/
namespace Talmud.MeirInvitationKnowledge
open Catalog

def test (v : Person) (i a g b : Prop) := v=«rabbi-meir» ∧ (i ∧ a ∨ g ∧ b)

theorem criterion (i a g b : Prop) :
    test «rabbi-meir» i a g b ∧ ¬test «rabbi-meir» False a g b ↔ i ∧ a ∧ (¬g ∨ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (i g a b : Prop) :
    test «rabbi-meir» i True g True ∧ ¬test «rabbi-meir» i a g b ↔ (i ∨ g) ∧ (i → ¬a) ∧ (g → ¬b) := by
  simp [test] at * <;> grind

end Talmud.MeirInvitationKnowledge
