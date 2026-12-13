import VerifiedTalmud.Catalog

namespace Talmud.LaterContentsScope
open Catalog

/- SOURCE: Bava Batra 79a:11–12.
MODELING: Rabba's initial restriction of the dispute to fields and trees is tested here for property consecrated empty. Growth distinguishes field or tree from cistern or dovecote. Test liability for any relevant benefit, without settling Abaye's subsequent challenge. -/

def first (benefitVessel : Prop) := benefitVessel

def other (p : Person) (growth : Prop) (benefitVessel : Prop) (benefitContents : Prop) := p=«rabbah-b-nachmani» ∧ (benefitVessel ∨ (growth ∧ benefitContents))

theorem isolatingTheDispute (growth : Prop) (benefitVessel : Prop) (benefitContents : Prop) : ¬(first benefitVessel ↔ other «rabbah-b-nachmani» growth benefitVessel benefitContents) ↔ growth ∧ benefitContents ∧ ¬benefitVessel := by
  unfold first other at *
  grind

theorem commonNegativeEvidence (growth : Prop) (benefitVessel : Prop) (benefitContents : Prop) : (¬first benefitVessel ∨ ¬other «rabbah-b-nachmani» growth benefitVessel benefitContents) → ¬benefitVessel ∧ (growth → (¬other «rabbah-b-nachmani» growth benefitVessel benefitContents ↔ ¬benefitContents)) := by
  unfold first other at *
  grind

end Talmud.LaterContentsScope
