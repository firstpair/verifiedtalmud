import VerifiedTalmud.Catalog

namespace Talmud.DoughVolume
open Catalog
set_option autoImplicit false

def adjust (p : Person) (s f v t : Nat) := p=«rabbi-meir» ∧ (s+v=t ∧ 0<f)

theorem excess (s f v t : Nat) (x : adjust «rabbi-meir» s f v t) : (t<s+f ↔ v<f) ∧ (s+f<t ↔ f<v) := by
  unfold adjust at *
  grind

theorem size (s f v t : Nat) (x : adjust «rabbi-meir» s f v t) : s+f-t=f-v ∧ t-(s+f)=v-f := by
  unfold adjust at *
  grind

end Talmud.DoughVolume
