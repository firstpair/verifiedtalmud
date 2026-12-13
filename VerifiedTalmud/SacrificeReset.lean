import VerifiedTalmud.Catalog

namespace Talmud.SacrificeReset
open Catalog
set_option autoImplicit false

def repeatAll (p : Person) (t o r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (o≤t ∧ r=t)

theorem gap (t o r : Nat) (h : repeatAll «rabbi-yochanan-b-napacha» t o r) : t-o<r ↔ 0<o := by
  unfold repeatAll at *
  grind

theorem equality (t o r : Nat) (h : repeatAll «rabbi-yochanan-b-napacha» t o r) (k : r=t-o) : o=0 ∧ r=t := by
  unfold repeatAll at *
  grind

end Talmud.SacrificeReset
