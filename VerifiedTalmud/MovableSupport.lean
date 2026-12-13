import VerifiedTalmud.Catalog

namespace Talmud.MovableSupport
open Catalog
set_option autoImplicit false

def maintenance (p : Person) (l m n : Nat) := (p=«rav-huna» ∧ n≤l+m) ∨ (p=«shmuel-(amora)» ∧ n≤l)

theorem diverge (l m n : Nat) : (maintenance «rav-huna» l m n ∧ ¬maintenance «shmuel-(amora)» l m n) ↔ l<n ∧ n-l≤m := by
  have distinct : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold maintenance at *
  grind

theorem convert (l m n : Nat) (x : maintenance «rav-huna» l m n) : maintenance «shmuel-(amora)» (l+m) 0 n ∧ (¬maintenance «shmuel-(amora)» l m n → 0<m) := by
  have distinct : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold maintenance at *
  grind

end Talmud.MovableSupport
