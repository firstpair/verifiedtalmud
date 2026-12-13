import VerifiedTalmud.Catalog

namespace Talmud.SignedDocumentCredibility
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:4:3.
MODELING: Separate Yose ben Abun's inference to truthfulness from the questioner's requirement of an oral attestation. Verified here means that attestation was supplied. No automatic remarriage rule is inferred. -/

def inference (p : Person) (knowsLimit : Prop) (truthful : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (knowsLimit → truthful)

def usable (truthful : Prop) (verified : Prop) := truthful ∧ verified

theorem attestationStillNeeded (knowsLimit : Prop) (truthful : Prop) (verified : Prop) : inference «rebbi-yose-b-rebbu-abun» knowsLimit truthful → knowsLimit → (usable truthful verified ↔ verified) := by
  unfold inference usable at *
  grind

theorem negativeEvidence (knowsLimit : Prop) (truthful : Prop) (verified : Prop) : inference «rebbi-yose-b-rebbu-abun» knowsLimit truthful → verified → ¬usable truthful verified → ¬knowsLimit ∧ ¬truthful := by
  unfold inference usable at *
  grind

end Talmud.SignedDocumentCredibility
