import VerifiedTalmud.Catalog

namespace Talmud.OfferingSequence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:2:1.
MODELING: Distinguish Shimon’s preferred ordering from the retrospective acceptance of the reverse sequence. Model completed events with distinct times. -/

def valid (p : Person) (offering drink : Nat) := p=«shimon-bar-yochai» ∧ (offering<drink ∨ drink<offering)

theorem gap (o d : Nat) : valid «shimon-bar-yochai» o d ∧ ¬o<d ↔ d<o := by
  unfold valid at *
  grind

theorem edge (o d k : Nat) : valid «shimon-bar-yochai» (o+k) d ∧ o+k<d ∧ ¬o+(k+1)<d ↔ o+k+1=d := by
  unfold valid at *
  grind

end Talmud.OfferingSequence
