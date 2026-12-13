import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 24a:7-8. Mar Kashisha asks whether impeded vows disprove the persuasion view. Rav Ashi reverses the direction of solicitation.
MODEL: Compare exposure to this objection only, conditional on absence of the listed impediments.
-/
namespace Talmud.InvitationDirection
open Catalog

def test (v : Person) (hostInitiates prevented : Prop) := ¬prevented ∧ (hostInitiates ↔ v=«mar-keshisha-son-of-rav-hisda»)

theorem exclusive (h p : Prop) :
    (test «mar-keshisha-son-of-rav-hisda» h p ∨ test «rav-ashi» h p) ↔ ¬p := by
  simp [test,«mar-keshisha-son-of-rav-hisda»,«rav-ashi»] at * <;> grind

theorem incompatible (h p : Prop) :
    ¬(test «mar-keshisha-son-of-rav-hisda» h p ∧ test «rav-ashi» h p) := by
  simp [test,«mar-keshisha-son-of-rav-hisda»,«rav-ashi»] at * <;> grind

end Talmud.InvitationDirection
