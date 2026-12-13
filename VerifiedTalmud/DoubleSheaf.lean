import VerifiedTalmud.Catalog

namespace Talmud.DoubleSheaf
open Catalog
set_option autoImplicit false

open scoped Classical

def eligible (p : Person) (n : Nat) (large : Prop) := p=«rav-huna» ∧ 0<n ∧ n+(if large then 1 else 0)≤2

theorem displace (n : Nat) : (eligible «rav-huna» n False ∧ ¬eligible «rav-huna» n True) ↔ n=2 := by
  unfold eligible at *
  grind

theorem notSelf (large : Prop) : ¬eligible «rav-huna» 0 large ∧ (eligible «rav-huna» 1 large ↔ eligible «rav-huna» 2 False) := by
  unfold eligible at *
  grind

end Talmud.DoubleSheaf
