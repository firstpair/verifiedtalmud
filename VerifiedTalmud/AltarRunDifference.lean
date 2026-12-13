import VerifiedTalmud.Catalog

namespace Talmud.AltarRunDifference
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:2:4.
MODELING: Compare the ordinary one-to-three ratio only with the aggregate ten by thirty-two, treating thirty-two as horizontal run. Do not reconcile the difficult intermediate finger unit. -/

def ordinary (rise : Nat) (run : Nat) := run=3*rise

def altar (rise : Nat) (run : Nat) := rise=10 ∧ run=32

theorem differentProportions (rise : Nat) (run : Nat) : altar rise run → ¬ordinary rise run ∧ run-3*rise=2 := by
  unfold ordinary altar at *
  grind

theorem noIntegralRiseAtThatRun (rise : Nat) (run : Nat) : altar rise run → ¬∃ h : Nat, ordinary h run := by
  unfold ordinary altar at *
  grind

end Talmud.AltarRunDifference
