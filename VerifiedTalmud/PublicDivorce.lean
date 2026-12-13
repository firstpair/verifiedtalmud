import VerifiedTalmud.Catalog

namespace Talmud.PublicDivorce
open Catalog
set_option autoImplicit false

def publicity (p : Person) (w s : Prop) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (w ∧ s ∧ 2≤n)

theorem formula (w s : Prop) (n : Nat) (x : n≥2) : ¬publicity «rabbi-yochanan-b-napacha» w s n ↔ ¬w ∨ ¬s := by
  unfold publicity at *
  grind

theorem boundary (w s : Prop) (n : Nat) (h : ¬publicity «rabbi-yochanan-b-napacha» w s n) (k : publicity «rabbi-yochanan-b-napacha» w s (n+1)) : w ∧ s ∧ n=1 := by
  unfold publicity at *
  grind

end Talmud.PublicDivorce
