import VerifiedTalmud.Catalog

namespace Talmud.CollectiveHalf
open Catalog
set_option autoImplicit false

def shares (p : Person) (t a b : Nat) := p=«rabi» ∧ (a+b=t ∧ a=b)

theorem parity (t a b : Nat) (x : shares «rabi» t a b) : 2*a=t ∧ 2*b=t ∧ t % 2=0 := by
  unfold shares at *
  grind

theorem merge (t a b u c d : Nat) (x : shares «rabi» t a b) (y : shares «rabi» u c d) : shares «rabi» (t+u) (a+c) (b+d) ∧ (a<c ↔ t<u) := by
  unfold shares at *
  grind

end Talmud.CollectiveHalf
