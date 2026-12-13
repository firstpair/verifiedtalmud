import VerifiedTalmud.Catalog

namespace Talmud.TearDomain
open Catalog
set_option autoImplicit false

def rents (p : Person) (a b n : Nat) := p=«shmuel-(amora)» ∧ ((a=0 ∧ b=0 ∧ n=0) ∨ (0<a ∧ 0<b ∧ n=2) ∨ ((a=0 ∧ 0<b ∨ b=0 ∧ 0<a) ∧ n=1))

theorem difference (a b n : Nat) (h : rents «shmuel-(amora)» a b n) : 1<n ↔ 0<a ∧ 0<b := by
  unfold rents at *
  grind

theorem cap (a b n : Nat) (h : rents «shmuel-(amora)» a b n) : n≤2 ∧ n≤a+b ∧ (a+b>2 → n<a+b) := by
  unfold rents at *
  grind

end Talmud.TearDomain
