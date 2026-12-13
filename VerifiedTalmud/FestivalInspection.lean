import VerifiedTalmud.Catalog

namespace Talmud.FestivalInspection
open Catalog

/- SOURCE: Moed Katan 7a:13–14.
MODELING: Use Rabbi’s reconciliation in paragraph fourteen alone. Compare lenient inspection in quarantine with the refusal for confirmed status. Leave the following formulation attributed to Rava separate. -/

def inspect (p : Person) quarantined (lenient : Prop) :=
 (p=«rabbi-meir» ∧ (lenient)) ∨ (p=rabi ∧ (quarantined ∧ lenient))

theorem contrast quarantined (lenient : Prop) : inspect «rabbi-meir» quarantined lenient ∧ ¬inspect rabi quarantined lenient ↔ ¬quarantined ∧ lenient := by
  have ne : «rabbi-meir» ≠ rabi := by decide
  unfold inspect; grind

theorem intersection quarantined (lenient : Prop) : ¬inspect rabi quarantined lenient ↔ ¬quarantined ∨ ¬lenient := by
  have ne : «rabbi-meir» ≠ rabi := by decide
  unfold inspect; grind

end Talmud.FestivalInspection
