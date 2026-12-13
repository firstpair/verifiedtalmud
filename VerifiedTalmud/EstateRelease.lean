import VerifiedTalmud.Catalog

namespace Talmud.EstateRelease
open Catalog
set_option autoImplicit false

def freeCount (p : Person) (adults minors : Nat) :=
  if p = «abba-shaul» then adults else adults+minors

theorem limiting (a m : Nat) :
    2 * freeCount «abba-shaul» a m < a+m ↔ a<m := by
  simp [freeCount]
  omega

theorem distinguish (a b c d : Nat) (h : a+b = c+d) :
    freeCount «abba-shaul» a b = freeCount «abba-shaul» c d ↔ b=d := by
  simp [freeCount]
  omega

end Talmud.EstateRelease
