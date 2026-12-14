import VerifiedTalmud.Catalog

namespace Talmud.EggRefund
open Catalog

/- SOURCE: Beitzah 7a:1–2.
MODELING: Compare Ammi’s void sale with the rejected price allowance. Model a refund of cash alone, ignoring return of the goods. Assume actual value no higher than the agreed price. -/

def voidSale (p : Person) (paid : Nat) (refund : Nat) := p=«rabbi-ammi» ∧ refund=paid

def allowance (paid : Nat) (actual : Nat) (refund : Nat) := refund=paid-actual

theorem sameCashResult (paid : Nat) (actual : Nat) (refund : Nat) : actual≤paid → voidSale «rabbi-ammi» paid refund → (allowance paid actual refund ↔ actual=0) := by
  unfold voidSale allowance at *
  grind

theorem disputedAmount (paid : Nat) (actual : Nat) (refund : Nat) : actual≤paid → voidSale «rabbi-ammi» paid refund → refund-(paid-actual)=actual := by
  unfold voidSale at *
  grind

end Talmud.EggRefund
