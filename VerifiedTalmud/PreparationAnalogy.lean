import VerifiedTalmud.Catalog

namespace Talmud.PreparationAnalogy
open Catalog

/- SOURCE: Pesachim 69a:8–9.
MODELING: Akiva’s counterexample to an inference that necessary preparatory acts override Sabbath. Fix seventh-day sprinkling and test the two simultaneous calendar conditions, without inferring a general rule for all preparations. -/

def instanceCase (p : Person) (seventh : Nat) (sabbath : Nat) (eve : Nat) := p=Person.akiva ∧ (seventh=sabbath ∧ seventh=eve)

theorem criterion (seventh : Nat) (sabbath : Nat) (eve : Nat) (h : sabbath≠eve) : ¬instanceCase Person.akiva seventh sabbath eve := by
  unfold instanceCase at *
  grind

theorem consequence (seventh : Nat) (sabbath : Nat) (eve : Nat) (other : Nat) (a : instanceCase Person.akiva seventh sabbath eve) (b : instanceCase Person.akiva other sabbath eve) : seventh=other := by
  unfold instanceCase at *
  grind

end Talmud.PreparationAnalogy
