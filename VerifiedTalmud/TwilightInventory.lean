import VerifiedTalmud.Catalog

namespace Talmud.TwilightInventory
open Catalog
set_option autoImplicit false

def slots (w c : Nat) := (8+w+c=10 ∧ 0<w ∧ 0<c)

theorem unique (w c : Nat) (x : slots w c) : w=1 ∧ c=1 := by
  unfold slots at *
  grind

theorem addition (w c f : Nat) (x : slots w c) (h : 0<f) : 10<8+w+c+f ∧ ¬slots w (c+f) := by
  unfold slots at *
  grind

end Talmud.TwilightInventory
