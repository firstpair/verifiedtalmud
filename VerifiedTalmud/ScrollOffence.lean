import VerifiedTalmud.Catalog

namespace Talmud.ScrollOffence
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:4:3.
MODELING: Hanin reports the schools’ thresholds, without identifying either founder as the speaker. Count unnecessary letters together. Leave Yudan’s interrupted writing unresolved. -/

def liable (p : Person) (hillelSchool : Bool) (n : Nat) :=
 p=«rebbi-hanin» ∧ n ≥ (if hillelSchool then 2 else 1)

theorem gap (n : Nat) : liable «rebbi-hanin» false n ∧ ¬liable «rebbi-hanin» true n ↔ n=1 := by
  simp [liable]; omega

theorem joined (a b : Nat) (h : ¬liable «rebbi-hanin» true a) (k : ¬liable «rebbi-hanin» true b) : liable «rebbi-hanin» true (a+b) ↔ liable «rebbi-hanin» false a ∧ liable «rebbi-hanin» false b := by
  simp [liable] at *; omega

end Talmud.ScrollOffence
