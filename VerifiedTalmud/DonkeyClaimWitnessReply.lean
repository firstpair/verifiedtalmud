import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 28b:11-12. Rabbah bar Rav Huna accepts the clarification of witnesses brought by the claimant after the additional fraud safeguard.
MODEL: Let s establish the identifying marks, t unambiguous favorable testimony and c a clarified answer accepted on the incident’s presumption. Test the new rule with and without that clarification.
-/
namespace Talmud.DonkeyClaimWitnessReply
open Catalog

def test (v : Person) (u s t c : Prop) := v=«rabbah-b-rav-huna» ∧ (s ∧ (t ∨ u ∧ c))

theorem criterion (s t c : Prop) :
    test «rabbah-b-rav-huna» True s t c ∧ ¬test «rabbah-b-rav-huna» False s t c ↔ s ∧ ¬t ∧ c := by
  simp [test] at * <;> grind

theorem boundary (t c : Prop) :
    (test «rabbah-b-rav-huna» True True t c ↔ test «rabbah-b-rav-huna» True False t c) ↔ ¬t ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.DonkeyClaimWitnessReply
