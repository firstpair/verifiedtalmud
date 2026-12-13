import VerifiedTalmud.Catalog

namespace Talmud.SharedTowel
open Catalog
set_option autoImplicit false

def cases (n t : Nat) (a : Prop) := (n=1 ∧ t=10 ∧ ¬a ∨ n=10 ∧ t=1 ∧ a)

theorem invariant (n t : Nat) (a : Prop) (x : cases n t a) : n+t=11 ∧ (a ↔ n>t) := by
  unfold cases at *
  grind

theorem reverse (n t : Nat) (a : Prop) (x : cases n t a) : cases t n (¬a) ∧ ¬cases t n a := by
  unfold cases at *
  grind

end Talmud.SharedTowel
