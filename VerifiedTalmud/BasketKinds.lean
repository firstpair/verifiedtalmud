import VerifiedTalmud.Catalog

namespace Talmud.BasketKinds
open Catalog
set_option autoImplicit false

def tithes (p : Person) (a b c : Nat) := p=«rabbi-akiva» ∧ (0<a ∧ 0<b ∧ 0<c)

theorem insufficient (a b c : Nat) (x : tithes «rabbi-akiva» a b c) : 3≤a+b+c ∧ ¬ tithes «rabbi-akiva» (a+b) 0 c := by
  unfold tithes at *
  grind

theorem minimal (a b c : Nat) (x : tithes «rabbi-akiva» a b c) (h : a+b+c≤3) : a=b ∧ b=c ∧ c=1 := by
  unfold tithes at *
  grind

end Talmud.BasketKinds
