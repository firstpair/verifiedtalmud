import VerifiedTalmud.Catalog

namespace Talmud.MyrtleRecovery
open Catalog

/- SOURCE: Sukkah 33a:5.
MODELING: Jeremiah’s unresolved alternatives. Assume the severance preceded opening and new growth resolves the sole material defect. -/

def restored (p : Person) (recovery : Nat) (useTime : Nat) := p=«rabbi-yirmeyah» ∧ recovery≤useTime

def permanent (opening : Nat) (recovery : Nat) (useTime : Nat) := recovery≤opening ∧ recovery≤useTime

theorem disputedInterval (opening : Nat) (recovery : Nat) (useTime : Nat) : restored «rabbi-yirmeyah» recovery useTime ∧ ¬permanent opening recovery useTime ↔ opening<recovery ∧ recovery≤useTime := by
  unfold restored permanent at *
  grind

theorem noRenewedDisagreement (opening : Nat) (recovery : Nat) (useTime : Nat) : recovery≤opening → (restored «rabbi-yirmeyah» recovery useTime ↔ permanent opening recovery useTime) := by
  unfold restored permanent at *
  grind

end Talmud.MyrtleRecovery
