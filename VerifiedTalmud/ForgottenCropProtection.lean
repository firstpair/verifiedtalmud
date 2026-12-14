import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 6:6:4. The discussion of Rabban Shimon ben Gamliel and Rabbi derives distinct results for like and unlike crops.
MODEL: Fix the stated sheaf-to-sheaf and standing-to-sheaf protections and the denial for two standing crops. Vary the disputed reverse transfer without treating the question as a final decision.
-/
namespace Talmud.ForgottenCropProtection
open Catalog

def test (v w : Person) (s t r : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«rabi» ∧ (t ∨ (s ∧ r))

theorem criterion (s t : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» «rabi» s t True ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «rabi» s t False ↔ s ∧ ¬t := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

theorem boundary (s t r : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» «rabi» s t r ↔ test «rabban-shimon-b-gamliel-(ii)» «rabi» t s r) ↔ (s ↔ t) ∨ r := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

end Talmud.ForgottenCropProtection
