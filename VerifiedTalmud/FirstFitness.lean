import VerifiedTalmud.Catalog

namespace Talmud.FirstFitness
open Catalog
set_option autoImplicit false

def fitness (p : Person) (a b : Nat) (s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s ↔ a+b=0))

theorem subperiods (a b : Nat) : (fitness «rabbi-yochanan-b-napacha» a b True ↔ a=0 ∧ b=0) ∧ (fitness «rabbi-yochanan-b-napacha» a b False ↔ 0<a ∨ 0<b) := by
  unfold fitness at *
  grind

theorem extend (a b k : Nat) (x : fitness «rabbi-yochanan-b-napacha» a b False) : fitness «rabbi-yochanan-b-napacha» a (b+k) False ∧ ¬fitness «rabbi-yochanan-b-napacha» (a+k) b True := by
  unfold fitness at *
  grind

end Talmud.FirstFitness
