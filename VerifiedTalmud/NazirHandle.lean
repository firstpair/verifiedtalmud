import VerifiedTalmud.Catalog

namespace Talmud.NazirHandle
open Catalog
set_option autoImplicit false

def remaining (r : Prop) (n : Nat) := ((r ∧ n=12) ∨ (¬r ∧ n=6))

theorem difference (a b : Nat) (x : remaining True a) (y : remaining False b) : a=2*b ∧ a+6=18 ∧ b+6=12 := by
  unfold remaining at *
  grind

theorem test (r : Prop) (n : Nat) (x : remaining r n) : (12<n+6 ↔ r) ∧ n+6≤18 := by
  unfold remaining at *
  grind

end Talmud.NazirHandle
