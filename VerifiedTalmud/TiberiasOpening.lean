import VerifiedTalmud.Catalog

namespace Talmud.TiberiasOpening
open Catalog
set_option autoImplicit false

/- Square balcony, central four-handbreadth opening. Integral
   dimensions in handbreadths, six per cubit. -/
def exceptionAt (p : Person) (tiberias : Prop) (side : Nat) :=
  p = «rebbi-yose-b-zemina» ∧ tiberias ∧ 4*6 ≤ side

theorem margins (t : Prop) (m : Nat) :
    exceptionAt «rebbi-yose-b-zemina» t (m+4+m) ↔ t ∧ 10≤m := by
  simp [exceptionAt]
  omega

theorem displaced (a b : Nat) (h : a+4+b=24) :
    exceptionAt «rebbi-yose-b-zemina» True (a+4+b) ∧
    ((10≤a ∧ 10≤b) ↔ a=b) := by
  simp [exceptionAt]
  omega

end Talmud.TiberiasOpening
