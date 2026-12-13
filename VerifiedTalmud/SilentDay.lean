import VerifiedTalmud.Catalog

namespace Talmud.SilentDay
open Catalog

/- SOURCE: Nedarim 72a:1–3.
MODELING: Isolate transfer to the father after hearing. Distinguish explicit annulment, confirmation and mere silence. Exclude simultaneous confirmation and annulment. -/

def silentDay (annul : Prop) (confirm : Prop) (elapsed : Nat) := ¬confirm ∧ (annul ∨ elapsed=0)

theorem criterion (annul : Prop) (confirm : Prop) (elapsed : Nat) : silentDay annul confirm elapsed ∧ ¬silentDay annul confirm (elapsed+1) ↔ ¬annul ∧ ¬confirm ∧ elapsed=0 := by
  unfold silentDay at *
  grind

theorem consequence (annul : Prop) (confirm : Prop) (elapsed : Nat) : silentDay annul confirm (elapsed+1) ↔ annul ∧ ¬confirm := by
  unfold silentDay at *
  grind

end Talmud.SilentDay
