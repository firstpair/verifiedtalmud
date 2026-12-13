import VerifiedTalmud.Catalog

namespace Talmud.PilgrimValue
open Catalog
set_option autoImplicit false

def appearance (p : Person) (u v : Nat) := p=«rabbi-oshaya» ∧ (0<u ∧ 0<v)

theorem middle (u v : Nat) (_h : appearance «rabbi-oshaya» u v) : (u≤v ∧ ¬2*u≤v) ↔ v-u<u ∧ u≤v := by
  unfold appearance at *
  grind

theorem small (u v : Nat) (h : appearance «rabbi-oshaya» u v) (k : v<u) : 0<u-v ∧ 2*u-v=u+(u-v) := by
  unfold appearance at *
  grind

end Talmud.PilgrimValue
