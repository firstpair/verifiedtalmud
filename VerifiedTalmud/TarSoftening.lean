import VerifiedTalmud.Catalog

namespace Talmud.TarSoftening
open Catalog
set_option autoImplicit false

def ready (p : Person) (t s f : Nat) := p=«rav-ashi» ∧ (s≤f ∧ s≤t)

theorem difference (t s f : Nat) (x : ready «rav-ashi» t s f) : ¬(f≤t) ↔ s≤t ∧ t<f := by
  unfold ready at *
  grind

theorem coincide (s f : Nat) : (ready «rav-ashi» s s f ∧ ¬f≤s) ↔ s<f := by
  unfold ready at *
  grind

end Talmud.TarSoftening
