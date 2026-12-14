import VerifiedTalmud.Catalog

namespace Talmud.MaturedOwnership
open Catalog
set_option autoImplicit false

def transmission (p : Person) (g o c : Prop) := p=«rav-ashi» ∧ ((g → o) ∧ (o → ¬c))

theorem later (g o c : Prop) (x : transmission «rav-ashi» g o c) (a : g) : o ∧ ¬c := by
  unfold transmission at *
  grind

theorem limits (g c : Prop) : (transmission «rav-ashi» g True c ∨ transmission «rav-ashi» g False c) ↔ ¬(g ∧ c) := by
  unfold transmission at *
  grind

end Talmud.MaturedOwnership
