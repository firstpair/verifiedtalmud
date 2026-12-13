import VerifiedTalmud.Catalog

namespace Talmud.RejoicingDays
open Catalog
set_option autoImplicit false

def basis (p : Person) (l : Prop) (t r : Nat) := p=«rabban-yochanan-b-zakkai» ∧ (t+r=7 ∧ (l → t=1) ∧ (¬l → t=7))

theorem gap (l : Prop) (t r : Nat) (h : basis «rabban-yochanan-b-zakkai» l t r) : (l ↔ r=6) ∧ (r=0 ∨ r=6) := by
  unfold basis at *
  by_cases x : l <;> grind

theorem precedent (l : Prop) (t r : Nat) (h : basis «rabban-yochanan-b-zakkai» l t r) (a : r<t) : ¬l ∧ t=7 ∧ r=0 := by
  unfold basis at *
  by_cases x : l <;> grind

end Talmud.RejoicingDays
