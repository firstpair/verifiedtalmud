import VerifiedTalmud.Catalog

namespace Talmud.AgentCancellation
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:8:1–2.
MODELING: Test the objection to Yohanan’s verbal revocation rule. Distinguish actual prior cancellation from precautions in uncertain marital cases. A precaution alone need not establish continued agency. -/

def unexplained (p : Person) (revoked : Prop) (precautions : Prop) (second : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (revoked ∧ second ∧ ¬precautions)

theorem criterion (revoked : Prop) (precautions : Prop) (second : Prop) (h : revoked ∧ second) : ¬unexplained «rabbi-yochanan-b-napacha» revoked precautions second ↔ precautions := by
  unfold unexplained at *
  grind

theorem consequence (revoked : Prop) (precautions : Prop) (second : Prop) (h : second ∧ ¬precautions) : unexplained «rabbi-yochanan-b-napacha» revoked precautions second ↔ revoked := by
  unfold unexplained at *
  grind

end Talmud.AgentCancellation
