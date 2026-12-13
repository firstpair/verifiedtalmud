import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 14b:6-7. Rav Pappa infers night consecration from the eligibility of independent libations for night offering.
MODEL: Test the reported implication and the supporting rule for daytime-only offerings. Consecration here is in a service vessel.
-/
namespace Talmud.NightLibationBridge
open Catalog

def test (v : Person) (offerNight consecrateNight bridge : Prop) := v=«rav-pappa» ∧ (bridge → (offerNight → consecrateNight)) ∧ (¬offerNight → ¬consecrateNight)

theorem criterion (o c : Prop) :
    test «rav-pappa» o c True ↔ (o ↔ c) := by
  simp [test] at * <;> grind

theorem boundary (o c : Prop) :
    test «rav-pappa» o c False ∧ ¬test «rav-pappa» o c True ↔ o ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.NightLibationBridge
