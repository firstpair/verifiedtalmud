import VerifiedTalmud.Catalog

namespace Talmud.ReleasedClaim
open Catalog
set_option autoImplicit false

open scoped Classical

noncomputable def value (p : Person) (n : Nat) (f : Prop) := if p=«shmuel-(amora)» ∧ f then 0 else n

theorem loss (n c : Nat) (x : 0<c) (y : c≤n) (f : Prop) : value «shmuel-(amora)» n f<c ↔ f := by
  unfold value at *
  grind

theorem equal (n m : Nat) (f : Prop) (h : n<m) : value «shmuel-(amora)» n f=value «shmuel-(amora)» m f ↔ f := by
  unfold value at *
  grind

end Talmud.ReleasedClaim
