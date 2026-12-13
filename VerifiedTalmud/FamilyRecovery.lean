import VerifiedTalmud.Catalog

namespace Talmud.FamilyRecovery
open Catalog
set_option autoImplicit false

def charge (p : Person) (n : Prop) (c x : Nat) := p=«ravin» ∧ (n → x=c) ∧ (¬n → x=0)

theorem identify (n : Prop) (c x : Nat) (a : 0<c) (h : charge «ravin» n c x) : (n ↔ 0<x) ∧ x≤c := by
  unfold charge at *
  by_cases a1 : n <;> grind

theorem sum (n : Prop) (a b c d : Nat) (h : charge «ravin» n a b) (g : charge «ravin» n c d) : charge «ravin» n (a+c) (b+d) := by
  unfold charge at *
  grind

end Talmud.FamilyRecovery
