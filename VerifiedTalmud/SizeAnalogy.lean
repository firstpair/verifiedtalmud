import VerifiedTalmud.Catalog

namespace Talmud.SizeAnalogy
open Catalog
set_option autoImplicit false

def majority (p : Person) (n t : Nat) := p=«rabbi-yose-b-chanina» ∧ (t<2*n)

theorem half (n t : Nat) (x : n≤t) : (majority «rabbi-yose-b-chanina» n t ↔ t-n<n) ∧ (t=2*n → ¬ majority «rabbi-yose-b-chanina» n t) := by
  unfold majority at *
  grind

theorem remainder (n t : Nat) (x : n≤t) : (majority «rabbi-yose-b-chanina» n t ↔ ¬ majority «rabbi-yose-b-chanina» (t-n) t ∧ n≠t-n) := by
  unfold majority at *
  grind

end Talmud.SizeAnalogy
