import VerifiedTalmud.Catalog

namespace Talmud.FaceAndForm
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:2:8.
MODELING: Restrict Yohanan's reported classification to the two discordant hypothetical forms in Mana's rejoinder. This is an analysis of the textual thought experiment only. -/

def rule (p : Person) (humanFace : Prop) (humanBody : Prop) (counts : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (humanBody ∧ ¬humanFace → ¬counts) ∧ (¬humanBody ∧ humanFace → counts)

theorem faceDeterminesMixedCases (humanFace : Prop) (humanBody : Prop) (counts : Prop) : rule «rabbi-yochanan-b-napacha» humanFace humanBody counts → ¬(humanFace ↔ humanBody) → (counts ↔ humanFace) ∧ ¬(counts ↔ humanBody) := by
  unfold rule at *
  grind

theorem outsideTheExamples (humanFace : Prop) (humanBody : Prop) : (humanFace ↔ humanBody) → rule «rabbi-yochanan-b-napacha» humanFace humanBody True ∧ rule «rabbi-yochanan-b-napacha» humanFace humanBody False := by
  unfold rule at *
  grind

end Talmud.FaceAndForm
