import VerifiedTalmud.Catalog

namespace Talmud.VacantOfficeCakes
open Catalog
set_option autoImplicit false

def options (p : Person) (m e t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (m=1 ∧ (e=1 ∨ e=0) ∧ t=m+e)

theorem reconstruct (m e t : Nat) (h : options «rabbi-yochanan-b-napacha» m e t) : 1≤t ∧ t≤2 ∧ (t=2 ↔ e≠0) := by
  unfold options at *
  grind

theorem eighth (m e t : Nat) (h : options «rabbi-yochanan-b-napacha» m e t) (x : Prop) (k : x → 0<e) : (x → t=2) ∧ (t=1 → ¬x) := by
  unfold options at *
  grind

end Talmud.VacantOfficeCakes
