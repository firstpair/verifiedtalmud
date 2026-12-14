import VerifiedTalmud.Catalog

namespace Talmud.RepeatedCategoryTest
open Catalog
set_option autoImplicit false

def scope (p : Person) (n : Nat) (k s : Prop) := p=«rabbi-shimon-b-lakish» ∧ (0<n ∧ (s ↔ k ∧ n=1))

theorem variety (n : Nat) (k s : Prop) (h : scope «rabbi-shimon-b-lakish» n k s) : (1<n → ¬s) ∧ (s → k) := by
  unfold scope at *
  grind

theorem addition (n : Nat) (k s : Prop) (x : scope «rabbi-shimon-b-lakish» n k s) (h : s) : n=1 ∧ ¬scope «rabbi-shimon-b-lakish» (n+1) k True := by
  unfold scope at *
  grind

end Talmud.RepeatedCategoryTest
