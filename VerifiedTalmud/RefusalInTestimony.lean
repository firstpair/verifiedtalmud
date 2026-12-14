import VerifiedTalmud.Catalog

namespace Talmud.RefusalInTestimony
open Catalog

/- SOURCE: Niddah 52b:5–7.
MODELING: Restrict to the stated signs for refusal. Keep the alternative term that Akiva declines to define as an independent proposition. -/

def meir (p : Person) (signs : Nat) := p=«rabbi-meir» ∧ signs<2

def akiva (p : Person) (signs : Nat) := p=Person.akiva ∧ signs<2

def comparison (alternate : Prop) := ¬alternate

theorem identicalCutoff (signs : Nat) : (meir «rabbi-meir» signs ↔ akiva Person.akiva signs) ∧ (akiva Person.akiva signs ↔ signs=0 ∨ signs=1) := by
  unfold meir akiva at *
  grind

theorem disputedProposal (signs : Nat) (alternate : Prop) : (comparison alternate ↔ akiva Person.akiva signs) ↔ (alternate ↔ 2≤signs) := by
  unfold akiva comparison at *
  grind

end Talmud.RefusalInTestimony
