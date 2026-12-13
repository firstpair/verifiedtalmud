import VerifiedTalmud.Catalog

namespace Talmud.GrapeEnhancement
open Catalog
set_option autoImplicit false

def possibility (p : Person) (n : Nat) (d c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (200<n ∧ (d ∨ c))

theorem distinguish (n : Nat) (d c : Prop) (x : 200<n) : (possibility «rabbi-yochanan-b-napacha» n d c ∧ ¬(d ∧ c)) ↔ (d ↔ ¬c) := by
  unfold possibility at *
  grind

theorem boundary (n k : Nat) (d c : Prop) (x : n≤200) : (possibility «rabbi-yochanan-b-napacha» (n+k) d c ↔ 200-n<k ∧ (d ∨ c)) := by
  unfold possibility at *
  grind

end Talmud.GrapeEnhancement
