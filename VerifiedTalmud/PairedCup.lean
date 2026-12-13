import VerifiedTalmud.Catalog

namespace Talmud.PairedCup
open Catalog
set_option autoImplicit false

def paired (p : Person) (n : Nat) := p=«rav-nahman-b-yitzhak» ∧ (n % 2=0)

theorem next (n : Nat) : (paired «rav-nahman-b-yitzhak» (n+1) ↔ ¬paired «rav-nahman-b-yitzhak» n) ∧ (paired «rav-nahman-b-yitzhak» (n+2) ↔ paired «rav-nahman-b-yitzhak» n) := by
  unfold paired
  grind

theorem order (n m : Nat) (x : paired «rav-nahman-b-yitzhak» n) (h : n>0) (y : paired «rav-nahman-b-yitzhak» m) : 2≤n ∧ (n<m → n+2≤m) := by
  unfold paired at *
  grind

end Talmud.PairedCup
