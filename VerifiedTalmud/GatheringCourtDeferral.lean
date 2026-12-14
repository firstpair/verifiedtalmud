import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 113a:9. Rav Nahman protects participants in two assemblies from conflicting hearings.
MODEL: Match each participant to the corresponding study period and isolate the later concern for evasion as an override. No exemption outside the stated periods is inferred.
-/
namespace Talmud.GatheringCourtDeferral
open Catalog

def test (v : Person) (k r t u f : Prop) := v=«rav-nachman-b-yaakov» ∧ (((k ∧ t ∨ r ∧ u) ∧ ¬f))

theorem criterion (k r f : Prop) :
    test «rav-nachman-b-yaakov» k r True False f ∧ ¬test «rav-nachman-b-yaakov» k r False True f ↔ k ∧ ¬r ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (k r t u : Prop) :
    test «rav-nachman-b-yaakov» k r t u False ∧ test «rav-nachman-b-yaakov» k r u t False ↔ (k ∧ r ∧ (t ∨ u) ∨ t ∧ u ∧ (k ∨ r)) := by
  simp [test] at * <;> grind

end Talmud.GatheringCourtDeferral
