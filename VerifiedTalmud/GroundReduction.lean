import VerifiedTalmud.Catalog

namespace Talmud.GroundReduction
open Catalog
set_option autoImplicit false

def counted (p : Person) (e d h : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (d≤e ∧ h+d=e)

theorem grass (e d h g : Nat) (x : counted «rebbi-yose-b-rebbu-abun» e d h) : h+g+d=e+g ∧ (0<g → h+g+d≠e) := by
  unfold counted at *
  grind

theorem compare (e d h s k : Nat) (x : counted «rebbi-yose-b-rebbu-abun» e d h) (y : counted «rebbi-yose-b-rebbu-abun» e s k) : (h<k ↔ s<d) := by
  unfold counted at *
  grind

end Talmud.GroundReduction
