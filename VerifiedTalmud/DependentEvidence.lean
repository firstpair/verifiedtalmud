import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 23b:16-20. The Rabbis confine Rabbi’s substantiation requirement to a possession claim deriving from the deed, unlike independent witnesses.
MODEL: Model whether this rationale calls for additional proof, holding the initial claim established.
-/
namespace Talmud.DependentEvidence
open Catalog

def test (v : Person) (additional dependent : Prop) := v=«rabi» ∧ additional ∧ dependent

theorem contrast (a : Prop) :
    (test «rabi» a True ∧ ¬test «rabi» a False) ↔ a := by
  simp [test] at * <;> grind

theorem counter (a d : Prop) :
    (a ∧ ¬test «rabi» a d) ↔ a ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.DependentEvidence
