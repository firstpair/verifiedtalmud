import VerifiedTalmud.Catalog

namespace Talmud.AdarBirthday
open Catalog
set_option autoImplicit false

def birthday (p : Person) (d e : Nat) (f : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (0<e ∧ (f ∧ d=e ∨ ¬f ∧ d=0))

theorem extension (d e : Nat) (f : Prop) (h : birthday «rabbi-shmuel-b-yitzhak» d e f) : (0<d ↔ f) ∧ d≤e := by
  unfold birthday at *
  grind

theorem separate (d e k : Nat) (f : Prop) (x : birthday «rabbi-shmuel-b-yitzhak» d e f) (y : birthday «rabbi-shmuel-b-yitzhak» k e (¬f)) : d+k=e ∧ d≠k := by
  unfold birthday at *
  grind

end Talmud.AdarBirthday
