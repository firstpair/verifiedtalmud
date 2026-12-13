import VerifiedTalmud.Catalog

namespace Talmud.RoyalEpithets
open Catalog
set_option autoImplicit false

def counts (p : Person) (n : Nat) := (p=«hezekiah» ∨ p=«sennacherib») ∧ n=8

theorem parity (x y : Nat) (h : counts «hezekiah» x) (k : counts «sennacherib» y) : x=y ∧ x+y=16 := by
  have distinct : «hezekiah» ≠ «sennacherib» := by decide
  unfold counts at *
  grind

theorem appellation (x y z : Nat) (h : counts «hezekiah» x) (k : counts «sennacherib» y) : (x+z=y ↔ z=0) ∧ ¬counts «hezekiah» (x+1) := by
  have distinct : «hezekiah» ≠ «sennacherib» := by decide
  unfold counts at *
  grind

end Talmud.RoyalEpithets
