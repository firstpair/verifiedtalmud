import VerifiedTalmud.Catalog

namespace Talmud.CourtyardLimit
open Catalog
set_option autoImplicit false

def measured (p : Person) (s m w : Nat) := p=«rav-huna» ∧ s<m ∧ m<s+w

theorem portions (s m w : Nat) (x : measured «rav-huna» s m w) : 0<m-s ∧ 0<s+w-m ∧ (m-s)+(s+w-m)=w := by
  unfold measured at *
  grind

theorem equal (s m w : Nat) (x : measured «rav-huna» s m w) : m-s=s+w-m ↔ 2*m=2*s+w := by
  unfold measured at *
  grind

end Talmud.CourtyardLimit
