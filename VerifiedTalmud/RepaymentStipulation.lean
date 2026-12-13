import VerifiedTalmud.Catalog

namespace Talmud.RepaymentStipulation
open Catalog

/- SOURCE: Shevuot 41b:4–6.
MODELING: Test Shmuel's proposed use of the absent-witness defense against the objection distinguishing a demand at collection from an original stipulation. Assume proof suffices in either setting. -/

def unqualified (p : Person) (proof : Prop) (absentWitnesses : Prop) := p=«shmuel-(amora)» ∧ (proof ∨ absentWitnesses)

def timed (early : Prop) (proof : Prop) (absentWitnesses : Prop) := proof ∨ (¬early ∧ absentWitnesses)

theorem disputedDefense (early : Prop) (proof : Prop) (absentWitnesses : Prop) : unqualified «shmuel-(amora)» proof absentWitnesses ∧ ¬timed early proof absentWitnesses ↔ early ∧ ¬proof ∧ absentWitnesses := by
  unfold unqualified timed at *
  grind

theorem evidenceAtCollection (early : Prop) (proof : Prop) (absentWitnesses : Prop) : ¬early → ¬proof → timed early proof absentWitnesses → unqualified «shmuel-(amora)» proof absentWitnesses ∧ ¬timed True proof absentWitnesses := by
  unfold unqualified timed at *
  grind

end Talmud.RepaymentStipulation
