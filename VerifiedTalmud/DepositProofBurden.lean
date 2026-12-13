import VerifiedTalmud.Catalog

namespace Talmud.DepositProofBurden
open Catalog

/- SOURCE: Bekhorot 18b:12.
MODELING: Rabbi Akiva treats loss as blocking presumed transfer. Count only transfer and proven deposit as possible grounds for recovery. -/

def deposit (p : Person) (loss : Prop) (conveyed : Prop) (proof : Prop) (claim : Prop) := p=Person.akiva ∧ (loss → ¬conveyed) ∧ (claim ↔ conveyed ∨ proof)

theorem residualGround (loss : Prop) (conveyed : Prop) (proof : Prop) (claim : Prop) : deposit Person.akiva loss conveyed proof claim → loss → (claim ↔ proof) := by
  unfold deposit at *
  grind

theorem diagnosticClaim (loss : Prop) (conveyed : Prop) (proof : Prop) (claim : Prop) : deposit Person.akiva loss conveyed proof claim → claim → ¬proof → conveyed ∧ ¬loss := by
  unfold deposit at *
  grind

end Talmud.DepositProofBurden
