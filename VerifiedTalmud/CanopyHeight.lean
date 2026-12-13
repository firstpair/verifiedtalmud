import VerifiedTalmud.Catalog
/-! 10b:6–8. RECONCILIATION Compare a roofed canopy with the objection from the bed, keeping to the stated height issue. -/
namespace Talmud.CanopyHeight
open Catalog

def permits (p : Person) (h : Nat) := p = «shmuel-(amora)» ∧ h < 10

theorem transition (h : Nat) :
    (permits «shmuel-(amora)» h ∧ ¬permits «shmuel-(amora)» (h+1)) ↔ h = 9 := by simp [permits]; omega

theorem reconcile (h k : Nat) (a : permits «shmuel-(amora)» h) (b : 10 ≤ k) : h < k := by
  simp [permits] at a; omega

end Talmud.CanopyHeight
