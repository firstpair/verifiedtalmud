import VerifiedTalmud.Catalog

namespace Talmud.ReadingClosure
open Catalog
set_option autoImplicit false

def reading (p : Person) (n : Nat) (c t : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (21≤n ∨ c ∨ t)

theorem explain (c t : Prop) (x : reading «rabbi-yochanan-b-napacha» 10 c t) (q : ¬c) : t ∧ ¬reading «rabbi-yochanan-b-napacha» 10 c False := by
  unfold reading at *
  grind

theorem short (n k : Nat) (h : n<21) : (reading «rabbi-yochanan-b-napacha» (n+k) False False ↔ 21-n≤k) ∧ reading «rabbi-yochanan-b-napacha» n True False := by
  unfold reading at *
  grind

end Talmud.ReadingClosure
