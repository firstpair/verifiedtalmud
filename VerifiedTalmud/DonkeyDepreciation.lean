import VerifiedTalmud.Catalog

namespace Talmud.DonkeyDepreciation
open Catalog
set_option autoImplicit false

def loss (p : Person) (d l x : Nat) := l<d ∧ x=d-l ∧ (p=«rabbi-yehudah-b-ilai» ∨ p=«shimon-bar-yochai»)

theorem alternative (d l x : Nat) (a : loss «shimon-bar-yochai» d l x) (b : 0<l) : 0<x ∧ x<d := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold loss at *
  grind

theorem compare (d l x k y : Nat) (a : loss «shimon-bar-yochai» d l x) (b : loss «rabbi-yehudah-b-ilai» d k y) : (x=y ↔ l=k) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold loss at *
  grind

end Talmud.DonkeyDepreciation
