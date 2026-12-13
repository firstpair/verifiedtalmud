import VerifiedTalmud.Catalog

namespace Talmud.AdditionSubtraction
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:4:4.
MODELING: Isolate Zeira’s simultaneous loss and gain condition in the concluding thirds example. Track a fixed total and compare each allotment with one third. -/

def redistribution (p : Person) (base : Nat) (first : Nat) (second : Nat) (third : Nat) := p=«rav-zera» ∧ first+second+third=3*base

theorem necessaryIncrease (base : Nat) (first : Nat) (second : Nat) (third : Nat) : redistribution «rav-zera» base first second third → first<base → second>base ∨ third>base := by
  unfold redistribution at *
  grind

theorem recoverDecrease (base : Nat) (first : Nat) (second : Nat) (third : Nat) : redistribution «rav-zera» base first second third → second>base → third>base → base-first=(second-base)+(third-base) := by
  unfold redistribution at *
  grind

end Talmud.AdditionSubtraction
