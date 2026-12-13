import VerifiedTalmud.Catalog

namespace Talmud.BackwardMil
open Catalog

/- SOURCE: Chullin 123a:1–2.
MODELING: Use arbitrary ticks per mil for Aha bar Yaakov’s inference on returning. Take the forward four-mil allowance inclusively and the return limit strictly. No practical ruling. -/

def required (p : Person) (ahead : Prop) (distance unit : Nat) :=
 p=«rav-aha-b-yaakov» ∧ ((ahead ∧ distance≤4*unit) ∨ (¬ahead ∧ distance<unit))

theorem gap (d u : Nat) : required «rav-aha-b-yaakov» True d u ∧ ¬required «rav-aha-b-yaakov» False d u ↔ u≤d ∧ d≤4*u := by
  unfold required at *
  grind

theorem edge (d u : Nat) : required «rav-aha-b-yaakov» False d u ∧ ¬required «rav-aha-b-yaakov» False (d+1) u ↔ d+1=u := by
  unfold required at *
  grind

end Talmud.BackwardMil
