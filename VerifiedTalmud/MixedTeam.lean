import VerifiedTalmud.Catalog

namespace Talmud.MixedTeam
open Catalog
set_option autoImplicit false

def roleCount (p : Person) (drivers seated : Nat) :=
  drivers + if p = «rabbi-meir» then 0 else seated

theorem difference (d s : Nat) (q : Person) (h : q ≠ «rabbi-meir») :
    roleCount q d s - roleCount «rabbi-meir» d s = s := by
  unfold roleCount at *
  grind

theorem recover (a b c d : Nat) (q : Person) (h : q ≠ «rabbi-meir»)
    (one : roleCount q a b = roleCount q c d)
    (two : roleCount «rabbi-meir» a b = roleCount «rabbi-meir» c d) :
    a = c ∧ b = d := by
  unfold roleCount at *
  grind

end Talmud.MixedTeam
