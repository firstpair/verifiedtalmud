import VerifiedTalmud.Catalog

namespace Talmud.SmallAccountAggregation
open Catalog
set_option autoImplicit false

def crossing (p : Person) (n t : Nat) := p=«rabi» ∧ (n<t ∧ t≤n+1)

theorem unique (n t : Nat) (x : crossing «rabi» n t) : n+1=t ∧ 0<t := by
  unfold crossing at *
  grind

theorem split (n t a b : Nat) (x : crossing «rabi» n t) (k : a+b=n) : a<t ∧ b<t ∧ t-a=b+1 := by
  unfold crossing at *
  grind

end Talmud.SmallAccountAggregation
