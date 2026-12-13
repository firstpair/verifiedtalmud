import VerifiedTalmud.Catalog

namespace Talmud.RoofCrossings
open Catalog
set_option autoImplicit false

def crossing (p : Person) (r : Prop) (i o : Nat) := p=«shmuel-(amora)» ∧ ((r ∧ i=1 ∧ o=1) ∨ (¬r ∧ i=0 ∧ o=0))

theorem paired (r : Prop) (i o : Nat) (x : crossing «shmuel-(amora)» r i o) : i=o ∧ i+o≠1 ∧ (i+o=2 ↔ r) := by
  unfold crossing at *
  grind

theorem changed (r s : Prop) (i o a b : Nat) (x : crossing «shmuel-(amora)» r i o) (y : crossing «shmuel-(amora)» s a b) : (i+o<a+b ↔ ¬r ∧ s) ∧ (i+o=a+b → i=a ∧ o=b) := by
  unfold crossing at *
  grind

end Talmud.RoofCrossings
