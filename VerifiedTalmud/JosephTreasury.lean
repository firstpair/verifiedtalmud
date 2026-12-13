import VerifiedTalmud.Catalog

namespace Talmud.JosephTreasury
open Catalog
set_option autoImplicit false

def wealth (p : Person) (e c r t : Nat) := p=«shmuel-(amora)» ∧ (t=e+c+r)

theorem outside (e c r t : Nat) (h : wealth «shmuel-(amora)» e c r t) : (t=e+c ↔ r=0) ∧ t-(e+c)=r := by
  unfold wealth at *
  grind

theorem departure (e c r t u : Nat) (h : wealth «shmuel-(amora)» e c r t) (x : u≤t) : (t-u=0 ↔ u=e+c+r) ∧ (u=e+c → t-u=r) := by
  unfold wealth at *
  grind

end Talmud.JosephTreasury
