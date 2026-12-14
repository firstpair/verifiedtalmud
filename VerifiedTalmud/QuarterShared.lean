import VerifiedTalmud.Catalog

namespace Talmud.QuarterShared
open Catalog
set_option autoImplicit false

def cups (p : Person) (a b c d u : Nat) := p=«rabbi-chiyya» ∧ (a+b+c+d=4*u)

theorem equal (a b c d u : Nat) (x : cups «rabbi-chiyya» a b c d u) (h : a=b ∧ b=c ∧ c=d) : a=u ∧ d=u := by
  unfold cups at *
  grind

theorem short (a b c d u : Nat) (x : cups «rabbi-chiyya» a b c d u) (h : a<u) : u<b ∨ u<c ∨ u<d := by
  unfold cups at *
  grind

end Talmud.QuarterShared
