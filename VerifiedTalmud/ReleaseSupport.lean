import VerifiedTalmud.Catalog

namespace Talmud.ReleaseSupport
open Catalog
set_option autoImplicit false

def retained (p : Person) (total protectedPart : Nat) :=
  if p = «hillel» then min total protectedPart else 0

theorem movement (n c k : Nat) (h : c+k ≤ n) :
    retained «hillel» n (c+k) = retained «hillel» n c + k := by
  simp [retained]
  omega

theorem saturation (n c : Nat) :
    retained «hillel» n c = n ↔ n ≤ c := by
  simp [retained]
  omega

end Talmud.ReleaseSupport
