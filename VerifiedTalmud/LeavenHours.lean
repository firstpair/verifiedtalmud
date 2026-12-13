import VerifiedTalmud.Catalog

namespace Talmud.LeavenHours
open Catalog

/- SOURCE: Avodah Zarah 68b:5–7.
MODELING: Abaye reports the Sages’ challenge. Independent batches run consecutively at the two stated speeds. This measures acceleration alone, leaving simultaneous impairment open. -/

def hours (p : Person) (mixed : Bool) (n : Nat) := if p=abaye ∧ mixed=true then n else 2*n

theorem gain (n : Nat) : hours abaye false n - hours abaye true n = n := by
  simp [hours]; omega

theorem deadline (n t : Nat) : hours abaye true n ≤ t ∧ t < hours abaye false n ↔ n ≤ t ∧ t < 2*n := by
  simp [hours]

end Talmud.LeavenHours
