import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 11a:2. Samuel the Little describes attending to learn while the rule reserves intercalation to invitees. The narrator explains the protective admission.
MODEL: Distinguish attendance from participation. Compare the stated rule with an overextension to every observer, without identifying the uninvited person.
-/
namespace Talmud.IntercalationDisclaimer
open Catalog

def test (v : Person) (strict invited participates present : Prop) := v=«shmuel-the-little» ∧ (participates → present) ∧ ((participates ∨ strict ∧ present) → invited)

theorem criterion (i p a : Prop) :
    test «shmuel-the-little» False i p a ∧ ¬test «shmuel-the-little» True i p a ↔ a ∧ ¬i ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (i a : Prop) :
    test «shmuel-the-little» False i True a ↔ i ∧ a := by
  simp [test] at * <;> grind

end Talmud.IntercalationDisclaimer
