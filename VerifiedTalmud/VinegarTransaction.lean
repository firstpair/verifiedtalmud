import VerifiedTalmud.Catalog

namespace Talmud.VinegarTransaction
open Catalog
set_option autoImplicit false

def market (p : Person) (a b c d : Nat) := p=«rabi» ∧ b<a ∧ c<d

theorem noUniform (a b c d : Nat) (x : market «rabi» a b c d) : ¬((a≤b ∧ c≤d) ∨ (b≤a ∧ d≤c)) := by
  unfold market at *
  grind

theorem exchange (a b c d : Nat) (x : market «rabi» a b c d) : 2≤(a-b)+(d-c) ∧ ¬market «rabi» b a d c := by
  unfold market at *
  grind

end Talmud.VinegarTransaction
