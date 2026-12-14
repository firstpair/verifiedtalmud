import VerifiedTalmud.Catalog

namespace Talmud.QuarterRestitution
open Catalog
set_option autoImplicit false

def splitValue (t l c : Nat) := (t=4*l ∧ t=4*c)

theorem net (t l c : Nat) (x : splitValue t l c) : 2*(l+c)=t ∧ t-l-c=l+c := by
  unfold splitValue at *
  grind

theorem substitution (t l c d : Nat) (x : splitValue t l c) (y : 0<d) (z : d≤c) : l+d+(c-d)=l+c ∧ ¬splitValue t (l+d) (c-d) := by
  unfold splitValue at *
  grind

end Talmud.QuarterRestitution
