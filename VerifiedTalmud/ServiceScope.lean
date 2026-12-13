import VerifiedTalmud.Catalog

namespace Talmud.ServiceScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (n : Nat) (s : Prop) := p=«rabbi-chiyya» ∧ ¬s ∧ n=2 ∨ p=«bar-kappara» ∧ s ∧ n=1

theorem difference (n m : Nat) (s t : Prop) (x : scope «rabbi-chiyya» n s) (y : scope «bar-kappara» m t) : n=m+1 ∧ (s ↔ ¬t) := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold scope at *
  grind

theorem constant (n : Nat) (s : Prop) (x : scope «rabbi-chiyya» n s ∨ scope «bar-kappara» n s) : 0<n ∧ (n=1 ↔ s) ∧ (n>1 ↔ ¬s) := by
  have distinct : «rabbi-chiyya» ≠ «bar-kappara» := by decide
  unfold scope at *
  grind

end Talmud.ServiceScope
