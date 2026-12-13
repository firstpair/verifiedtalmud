import VerifiedTalmud.Catalog

namespace Talmud.InducedDamage
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:4:6.
MODELING: Abba bar Rav Huna charges the instigator for consequential harm. Split losses by proven causal connection, with exact recovery only for that component. -/

def assessment (p : Person) (direct : Nat) (paid : Nat) := p=«abba-b-rab-huna» ∧ paid=direct

theorem wholeBill (direct : Nat) (other : Nat) (paid : Nat) : assessment «abba-b-rab-huna» direct paid → (paid=direct+other ↔ other=0) := by
  unfold assessment at *
  grind

theorem causalReassignment (direct : Nat) (other : Nat) (paid : Nat) (nextPaid : Nat) : assessment «abba-b-rab-huna» direct paid → 0<other → assessment «abba-b-rab-huna» (direct+other) nextPaid → paid<nextPaid := by
  unfold assessment at *
  grind

end Talmud.InducedDamage
