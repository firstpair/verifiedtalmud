import VerifiedTalmud.Catalog

namespace Talmud.CaneCompany
open Catalog
set_option autoImplicit false

def canes (p : Person) (c : Prop) (g u : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (c ∧ 0<u ∧ g<3*u)

theorem gap (c : Prop) (g u : Nat) (h : 0<u) : (g<3*u ∧ ¬canes «rabbi-yehudah-b-ilai» c g u) ↔ g<3*u ∧ ¬c := by
  unfold canes at *
  grind

theorem insert (a b u : Nat) (h : canes «rabbi-yehudah-b-ilai» True a u) (k : canes «rabbi-yehudah-b-ilai» True b u) : a+b+2≤6*u ∧ (¬canes «rabbi-yehudah-b-ilai» True (a+b) u ↔ 3*u≤a+b) := by
  unfold canes at *
  grind

end Talmud.CaneCompany
