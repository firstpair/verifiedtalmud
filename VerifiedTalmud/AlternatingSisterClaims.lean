import VerifiedTalmud.Catalog

namespace Talmud.AlternatingSisterClaims
open Catalog
set_option autoImplicit false

def recognized (f n : Nat) := (f≤n ∧ n≤5 ∧ n % 2=f % 2)

theorem exclusive (n : Nat) (h : 2≤n) (k : n≤5) : (recognized 1 n ↔ ¬recognized 2 n) := by
  unfold recognized at *
  grind

theorem adjacent (f n : Nat) (x : recognized f n) : ¬recognized f (n+1) ∧ (recognized f (n+2) ↔ n≤3) := by
  unfold recognized at *
  grind

end Talmud.AlternatingSisterClaims
