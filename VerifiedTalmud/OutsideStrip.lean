import VerifiedTalmud.Catalog

namespace Talmud.OutsideStrip
open Catalog
set_option autoImplicit false

def rights (p : Person) (w s : Nat) (r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (0<w ∧ w≤s ∧ ¬r)

theorem strip (w s : Nat) (x : rights «rabbi-yochanan-b-napacha» w s False) : 0<s ∧ ¬ rights «rabbi-yochanan-b-napacha» w s True := by
  unfold rights at *
  grind

theorem extension (w s k : Nat) (r : Prop) (x : rights «rabbi-yochanan-b-napacha» w s r) : rights «rabbi-yochanan-b-napacha» w (s+k) r ∧ ¬ rights «rabbi-yochanan-b-napacha» w (s+k) True := by
  unfold rights at *
  grind

end Talmud.OutsideStrip
