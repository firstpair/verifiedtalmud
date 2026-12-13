import VerifiedTalmud.Catalog

namespace Talmud.AssemblyElders
open Catalog
set_option autoImplicit false

def assembly (p : Person) (s e : Nat) := p=«mar-zutra» ∧ (2≤s ∧ 10≤s+e)

theorem shortfall (s e : Nat) (h : s+e=10) : (assembly «mar-zutra» s e ↔ e≤8) ∧ ¬(10≤e ∧ 2≤s) := by
  unfold assembly at *
  grind

theorem recruit (s e k : Nat) : (assembly «mar-zutra» (s+k) e ↔ 2-s≤k ∧ 10-(s+e)≤k) := by
  unfold assembly at *
  grind

end Talmud.AssemblyElders
