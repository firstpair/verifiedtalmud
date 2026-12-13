import VerifiedTalmud.Catalog

namespace Talmud.EvenCongregation
open Catalog
set_option autoImplicit false

def majority (p : Person) (i t : Nat) (m : Prop) := p=«rabbi-meir» ∧ (t<i ∨ (t=i ∧ m))

theorem tie (i t : Nat) : (majority «rabbi-meir» i t True ∧ ¬ majority «rabbi-meir» i t False) ↔ i=t := by
  unfold majority at *
  grind

theorem both (i t : Nat) (m : Prop) : (majority «rabbi-meir» i t m ∧ majority «rabbi-meir» t i m) ↔ i=t ∧ m := by
  unfold majority at *
  grind

end Talmud.EvenCongregation
