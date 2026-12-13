import VerifiedTalmud.Catalog

namespace Talmud.GiftBurdenShift
open Catalog

/- SOURCE: Bava Batra 153b:2–3.
MODELING: Compare Natan's present-condition presumption with Jacob's standing burden on recipients. Use proof obligations, not success in proving a claim. Jacob's further identity is unspecified. -/

def natan (p : Person) (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) := p=«rabbi-natan-habavli» ∧ (donorProof ↔ healthy) ∧ (recipientProof ↔ ¬healthy)

def jacob (donorProof : Prop) (recipientProof : Prop) := ¬donorProof ∧ recipientProof

theorem whichPartyMustProve (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) : natan «rabbi-natan-habavli» healthy donorProof recipientProof → (donorProof ↔ ¬recipientProof) := by
  unfold natan at *
  grind

theorem agreementCondition (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) : natan «rabbi-natan-habavli» healthy donorProof recipientProof → (jacob donorProof recipientProof ↔ ¬healthy) := by
  unfold natan jacob at *
  grind

end Talmud.GiftBurdenShift
