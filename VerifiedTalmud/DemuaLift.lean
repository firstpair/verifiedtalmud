import VerifiedTalmud.Catalog

namespace Talmud.DemuaLift
open Catalog
set_option autoImplicit false

def lift (p : Person) (holy ordinary : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 0 < holy ∧ 101*holy ≤ holy+ordinary

theorem deficit (h n add : Nat) (pos : 0 < h) :
    lift «rabbi-yehudah-b-ilai» h (n+add) ↔ 100*h-n ≤ add := by
  simp [lift,pos]
  omega

theorem aggregate (a b c d : Nat) (x : lift «rabbi-yehudah-b-ilai» a b) (y : lift «rabbi-yehudah-b-ilai» c d) :
    lift «rabbi-yehudah-b-ilai» (a+c) (b+d) := by
  simp only [lift,true_and] at *
  omega

end Talmud.DemuaLift
