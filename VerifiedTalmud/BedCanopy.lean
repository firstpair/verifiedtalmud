import VerifiedTalmud.Catalog

namespace Talmud.BedCanopy
open Catalog
set_option autoImplicit false

def spread (p : Person) (f t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ f=0 ∧ 0<t

theorem group (a b c d : Nat) : spread «rabbi-yochanan-b-napacha» (a+c) (b+d) ↔ (spread «rabbi-yochanan-b-napacha» a b ∧ c=0 ∨ spread «rabbi-yochanan-b-napacha» c d ∧ a=0) := by
  unfold spread at *
  grind

theorem repair (f t k : Nat) (x : 0<f) (y : k≤f) : spread «rabbi-yochanan-b-napacha» (f-k) (t+k) ↔ k=f := by
  unfold spread at *
  grind

end Talmud.BedCanopy
