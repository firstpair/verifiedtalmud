import VerifiedTalmud.Catalog

namespace Talmud.FiveQualities
open Catalog
set_option autoImplicit false

def qualities (p : Person) (a b : Nat) := p=«rabbi-ammi» ∧ (a≤2 ∧ b≤3 ∧ 5≤a+b)

theorem complete (a b : Nat) (x : qualities «rabbi-ammi» a b) : a=2 ∧ b=3 ∧ ¬qualities «rabbi-ammi» (a-1) b := by
  unfold qualities at *
  grind

theorem missing (a b : Nat) (h : a≤2) (k : b≤3) : (¬qualities «rabbi-ammi» a b ↔ 0<(2-a)+(3-b)) ∧ (a+b=4 → (a=1 ∧ b=3 ∨ a=2 ∧ b=2)) := by
  unfold qualities at *
  grind

end Talmud.FiveQualities
