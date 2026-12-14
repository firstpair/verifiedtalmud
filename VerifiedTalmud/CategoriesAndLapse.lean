import VerifiedTalmud.Catalog

namespace Talmud.CategoriesAndLapse
open Catalog
set_option autoImplicit false

def assessment (p : Person) (n c : Nat) (s : Prop) := p=«rabbi-yose-b-chalafta» ∧ (0<n ∧ ((s ∧ c=n) ∨ (¬s ∧ c=1)))

theorem identification (n c : Nat) (s : Prop) (h : assessment «rabbi-yose-b-chalafta» n c s) (k : 1<n) : (s ↔ 1<c) ∧ (¬s ↔ c=1) := by
  unfold assessment at *
  grind

theorem collision (n c : Nat) : (assessment «rabbi-yose-b-chalafta» n c True ∧ assessment «rabbi-yose-b-chalafta» n c False) ↔ n=1 ∧ c=1 := by
  unfold assessment at *
  grind

end Talmud.CategoriesAndLapse
