import VerifiedTalmud.Catalog

namespace Talmud.CompressedReports
open Catalog
set_option autoImplicit false

def compress (p : Person) (a b : Nat) (f : Prop) := p=«rabbi-meir» ∧ ((b≤a → f))

theorem short (a b : Nat) (f : Prop) (x : compress «rabbi-meir» a b f) (y : b<a) : f := by
  unfold compress at *
  grind

theorem counter (a b : Nat) (x : b≤a) : ¬compress «rabbi-meir» a b False ∧ compress «rabbi-meir» a b True := by
  unfold compress at *
  grind

end Talmud.CompressedReports
