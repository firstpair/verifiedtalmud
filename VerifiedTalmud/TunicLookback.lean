import VerifiedTalmud.Catalog

namespace Talmud.TunicLookback
open Catalog
set_option autoImplicit false

def supported (p : Person) (e h d : Nat) := p=«rabbi-yudan» ∧ (e≤h ∧ d≤h-e)

theorem fullDay (e h : Nat) : supported «rabbi-yudan» e h 24 ↔ e+24≤h := by
  unfold supported at *
  grind

theorem bound (e h d : Nat) (h₁ : supported «rabbi-yudan» e h d) (h₂ : h<e+24) : d<24 ∧ e+d≤h := by
  unfold supported at *
  grind

end Talmud.TunicLookback
