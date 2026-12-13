import VerifiedTalmud.Catalog

namespace Talmud.SplitDeposit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 6:7:3.
MODELING: Model Yishmael's initial equal halves followed by redirection of the unpaid half under the second court. Young denotes the planned payment, not a completed payment. -/

def firstPlan (p : Person) (deposit : Nat) (elders : Nat) (young : Nat) := p=«rabbi-yishmael-b-yose» ∧ elders=young ∧ deposit=elders+young

def revision (deposit : Nat) (elders : Nat) (tenant : Nat) := deposit=elders+tenant

theorem equalRedirection (deposit : Nat) (elders : Nat) (young : Nat) (tenant : Nat) : firstPlan «rabbi-yishmael-b-yose» deposit elders young → revision deposit elders tenant → tenant=young ∧ 2*tenant=deposit := by
  unfold firstPlan revision at *
  grind

theorem doublePaymentExcluded (deposit : Nat) (elders : Nat) (young : Nat) (tenant : Nat) : firstPlan «rabbi-yishmael-b-yose» deposit elders young → revision deposit elders tenant → 0<deposit → deposit<elders+young+tenant := by
  unfold firstPlan revision at *
  grind

end Talmud.SplitDeposit
