import VerifiedTalmud.Catalog

namespace Talmud.AbsentProvider
open Catalog
set_option autoImplicit false

def recover (p : Person) (spent : Nat) (sworn : Bool) :=
  if p = «rabbi-dosa-b-harkinas» ∧ sworn = true then spent else 0

theorem difference (n : Nat) (s : Bool) :
    recover «rabban-yochanan-b-zakkai» n s < recover «rabbi-dosa-b-harkinas» n s ↔
      0 < n ∧ s = true := by
  cases s <;> simp [recover, show «rabban-yochanan-b-zakkai» ≠ «rabbi-dosa-b-harkinas» by decide]

theorem preservation (a b : Nat) (s t : Bool)
    (h : recover «rabbi-dosa-b-harkinas» a s + recover «rabbi-dosa-b-harkinas» b t = a+b) :
    (0 < a → s = true) ∧ (0 < b → t = true) := by
  cases s <;> cases t <;> simp [recover] at * <;> omega

end Talmud.AbsentProvider
