import VerifiedTalmud.Catalog

namespace Talmud.SevenDayView
open Catalog

/- SOURCE: Ketubot 17a:8.
MODELING: Yonatan’s reported seven-day allowance for the specified purpose is expressly rejected. Model its scope only with one-based days. -/

def reported (p : Person) (day : Nat) (purpose : Prop) := p=«rabbi-yonatan» ∧ 1≤day ∧ day≤7 ∧ purpose

theorem expiration (day : Nat) (elapsed : Nat) (purpose : Prop) : reported «rabbi-yonatan» day purpose → (¬reported «rabbi-yonatan» (day+elapsed) purpose ↔ 8-day≤elapsed) := by
  unfold reported at *
  grind

theorem terminalBoundary (day : Nat) (purpose : Prop) : reported «rabbi-yonatan» day purpose ∧ ¬reported «rabbi-yonatan» (day+1) purpose ↔ day=7 ∧ purpose := by
  unfold reported at *
  grind

end Talmud.SevenDayView
