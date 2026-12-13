import VerifiedTalmud.Catalog

namespace Talmud.HalfPerutaClaims
open Catalog
set_option autoImplicit false

def fullClaim (a b v : Nat) := (v≤a ∧ v≤b)

theorem split (a b v : Nat) (x : 0<v) (h : a+b=v) : ¬ fullClaim a b v ∧ fullClaim v v v := by
  unfold fullClaim at *
  grind

theorem double (a b v : Nat) (x : fullClaim a b v) : 2*v≤a+b ∧ (a+b=2*v ↔ a=v ∧ b=v) := by
  unfold fullClaim at *
  grind

end Talmud.HalfPerutaClaims
