import VerifiedTalmud.Catalog

namespace Talmud.EikhaCount
open Catalog
set_option autoImplicit false

def reading (p : Person) (k s t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (1+10+k+5=t ∧ t=s)

theorem missingLetter (k t : Nat) (h : reading «rabbi-yochanan-b-napacha» k 36 t) : k=20 ∧ t=36 := by
  unfold reading at *
  grind

theorem change (k s t u v : Nat) (h : reading «rabbi-yochanan-b-napacha» k s t) (j : reading «rabbi-yochanan-b-napacha» (k+u) v v) : v=s+u ∧ (s=v ↔ u=0) := by
  unfold reading at *
  grind

end Talmud.EikhaCount
