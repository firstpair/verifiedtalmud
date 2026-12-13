import VerifiedTalmud.Catalog

namespace Talmud.SeparateOffenses
open Catalog
set_option autoImplicit false

def distinctCount (report : Person) (single triple : Nat) :=
  if report = «rabbi-yochanan-b-napacha» then single + 3*triple else 0

theorem separates (n m : Nat) : distinctCount «rabbi-yochanan-b-napacha» n m = n+m ↔ m = 0 := by
  unfold distinctCount at *
  grind

theorem recover (n m x y : Nat) (bodies : n+m=x+y)
    (counts : distinctCount «rabbi-yochanan-b-napacha» n m = distinctCount «rabbi-yochanan-b-napacha» x y) : n=x ∧ m=y := by
  unfold distinctCount at *
  grind

end Talmud.SeparateOffenses
