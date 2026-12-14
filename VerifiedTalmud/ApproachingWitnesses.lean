import VerifiedTalmud.Catalog

namespace Talmud.ApproachingWitnesses
open Catalog

/- SOURCE: Bava Kamma 75a:9–10.
MODELING: Assume the admission described. Test Shmuel’s suggested withdrawal of approaching witnesses against the proposed inference from payment of principal alone. Do not decide the subsequent challenge. -/

def report (p : Person) (approach : Prop) (principalOnly : Prop) := p=rav ∧ approach ∧ principalOnly

def reply (p : Person) (approach : Prop) (testify : Prop) := p=«shmuel-(amora)» ∧ (approach → ¬testify)

def evidence (testify : Prop) (principalOnly : Prop) := principalOnly ∧ testify

theorem withdrawalBlocksProof (approach : Prop) (testify : Prop) (principalOnly : Prop) : report rav approach principalOnly → reply «shmuel-(amora)» approach testify → ¬evidence testify principalOnly := by
  unfold report reply evidence at *
  grind

theorem whatIsNeeded (approach : Prop) (testify : Prop) (principalOnly : Prop) : report rav approach principalOnly → (evidence testify principalOnly ↔ ¬reply «shmuel-(amora)» approach testify) := by
  unfold report reply evidence at *
  grind

end Talmud.ApproachingWitnesses
