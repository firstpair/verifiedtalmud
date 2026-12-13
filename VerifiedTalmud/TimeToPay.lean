import VerifiedTalmud.Catalog

namespace Talmud.TimeToPay
open Catalog
set_option autoImplicit false

def account (p : Person) (a r : Nat) := p=«rabbi-akiva» ∧ (a+r=400)

theorem balance (a r : Nat) (h : account «rabbi-akiva» a r) : a≤400 ∧ (r=0 ↔ a=400) := by
  unfold account at *
  grind

theorem installments (a r b s : Nat) (h : account «rabbi-akiva» a r) (k : account «rabbi-akiva» b s) (x : a<b) : s<r ∧ b-a=r-s := by
  unfold account at *
  grind

end Talmud.TimeToPay
