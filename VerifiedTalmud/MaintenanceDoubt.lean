import VerifiedTalmud.Catalog

namespace Talmud.MaintenanceDoubt
open Catalog

/- SOURCE: Ketubot 107b:7–8.
MODELING: In Shmuel’s proposed reply the concerns are funds left in advance or adequate earnings. Treat these as alternative explanations, without deciding entitlement. -/

def maintenanceDoubt (p : Person) (reserve : Prop) (earnings : Nat) (needs : Nat) := p=«shmuel-(amora)» ∧ (reserve ∨ needs≤earnings)

theorem criterion (reserve : Prop) (earnings : Nat) (needs : Nat) : ¬maintenanceDoubt «shmuel-(amora)» reserve earnings needs ↔ ¬reserve ∧ earnings<needs := by
  unfold maintenanceDoubt at *
  grind

theorem consequence (reserve : Prop) (earnings : Nat) (needs : Nat) (h : ¬maintenanceDoubt «shmuel-(amora)» reserve earnings needs) (d : Nat) : maintenanceDoubt «shmuel-(amora)» reserve (earnings+d) needs ↔ needs-earnings≤d := by
  unfold maintenanceDoubt at *
  grind

end Talmud.MaintenanceDoubt
