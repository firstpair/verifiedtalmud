import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveTroubles
open Catalog
set_option autoImplicit false

def overlap (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤b ∧ b<c)

theorem remaining (a b c : Nat) (h : overlap «rabbi-yochanan-b-napacha» a b c) : 0<c-b ∧ b-a<c-a := by
  unfold overlap at *
  grind

theorem bound (a b c d : Nat) (h : overlap «rabbi-yochanan-b-napacha» a b c) (k : overlap «rabbi-yochanan-b-napacha» b c d) : d-a=(b-a)+(c-b)+(d-c) ∧ 2≤d-a := by
  unfold overlap at *
  grind

end Talmud.SuccessiveTroubles
