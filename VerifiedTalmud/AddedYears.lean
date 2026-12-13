import VerifiedTalmud.Catalog

namespace Talmud.AddedYears
open Catalog
set_option autoImplicit false

def extension (p : Person) (o n : Nat) := p=«hezekiah» ∧ (n=o+15)

theorem window (o n t : Nat) (x : extension «hezekiah» o n) (y : o≤t) : t<n ↔ t-o<15 := by
  unfold extension at *
  grind

theorem midpoint (o n t : Nat) (x : extension «hezekiah» o n) (y : o≤t) (z : t≤n) : t-o<n-t ↔ t-o≤7 := by
  unfold extension at *
  grind

end Talmud.AddedYears
