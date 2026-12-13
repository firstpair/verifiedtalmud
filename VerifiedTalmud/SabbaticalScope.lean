import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalScope
open Catalog
set_option autoImplicit false

/- Count whole years under the court's hypothetical rule. -/
def partialLoss (speaker : Person) (cycles exceptionCount : Nat) :=
  speaker = «rav-zera» ∧ 0 < exceptionCount ∧ exceptionCount < 7*cycles

theorem seventh (k : Nat) :
    partialLoss «rav-zera» k k ↔ 0 < k := by
  simp [partialLoss]
  omega

theorem scale (n m : Nat) (h : n≤7) (j : m≤7) :
    partialLoss «rav-zera» 2 (n+m) ∧ ¬partialLoss «rav-zera» 1 n ∧ ¬partialLoss «rav-zera» 1 m ↔
      n=7 ∧ m=0 ∨ n=0 ∧ m=7 := by
  simp [partialLoss]
  omega

end Talmud.SabbaticalScope
