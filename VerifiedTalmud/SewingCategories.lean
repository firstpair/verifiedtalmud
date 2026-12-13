import VerifiedTalmud.Catalog

namespace Talmud.SewingCategories
open Catalog
set_option autoImplicit false

def labels (p : Person) (n : Nat) (k : Prop) := p=«rav» ∧ ((k ∧ n=2) ∨ (¬k ∧ n=1))

theorem count (n : Nat) (k : Prop) (x : labels «rav» n k) : 1≤n ∧ n≤2 ∧ (n>1 ↔ k) := by
  unfold labels at *
  grind

theorem difference (n m : Nat) (x : labels «rav» n True) (y : labels «rav» m False) : n=m+1 ∧ ¬labels «rav» m True := by
  unfold labels at *
  grind

end Talmud.SewingCategories
