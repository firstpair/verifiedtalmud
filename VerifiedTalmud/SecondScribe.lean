import VerifiedTalmud.Catalog

namespace Talmud.SecondScribe
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:3:8.
MODELING: Abin’s report in Hizkiyah’s name says the second scribe earns. Model that as a positive second fee in a two-fee ledger. The first payment and sums are hypothetical. -/

def ledger (p : Person) (firstFee : Nat) (secondFee : Nat) (total : Nat) := p=«rabbi-hizkiyah» ∧ total=firstFee+secondFee ∧ 0<secondFee

theorem firstFeeBound (firstFee : Nat) (secondFee : Nat) (total : Nat) : ledger «rabbi-hizkiyah» firstFee secondFee total → firstFee<total := by
  unfold ledger at *
  grind

theorem paymentRecovery (firstFee : Nat) (secondFee : Nat) (total : Nat) : ledger «rabbi-hizkiyah» firstFee secondFee total → (secondFee>firstFee ↔ 2*firstFee<total) := by
  unfold ledger at *
  grind

end Talmud.SecondScribe
