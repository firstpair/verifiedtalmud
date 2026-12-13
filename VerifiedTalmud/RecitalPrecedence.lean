import VerifiedTalmud.Catalog

namespace Talmud.RecitalPrecedence
open Catalog
set_option autoImplicit false

def order (p : Person) (s k v : Nat) := p=«rabbi-yehoshua-b-korha» ∧ (s<k ∧ k<v)

theorem span (s k v : Nat) (h : order «rabbi-yehoshua-b-korha» s k v) : s+2≤v ∧ ¬order «rabbi-yehoshua-b-korha» s v k := by
  unfold order at *
  grind

theorem compact (s k v : Nat) (h : order «rabbi-yehoshua-b-korha» s k v) : v=s+2 ↔ k=s+1 ∧ v=k+1 := by
  unfold order at *
  grind

end Talmud.RecitalPrecedence
