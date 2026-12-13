import VerifiedTalmud.Catalog

namespace Talmud.ImpudentCourtOutcome
open Catalog

/- SOURCE: Sanhedrin 87b:9.
MODELING: Distinguish civil validity from propriety for a ruling by two. Test a downstream effect that needs a valid ruling unless supported independently. The downstream model is conditional. -/

def shmuel (p : Person) (valid : Prop) (improper : Prop) := p=«shmuel-(amora)» ∧ valid ∧ improper

def abbahu (p : Person) (valid : Prop) := p=«rabbi-abahu» ∧ ¬valid

def dependency (valid : Prop) (effect : Prop) (otherGround : Prop) := effect ↔ valid ∨ otherGround

theorem detectableDifference (valid : Prop) (improper : Prop) (effect : Prop) (otherGround : Prop) : (shmuel «shmuel-(amora)» valid improper ∨ abbahu «rabbi-abahu» valid) → dependency valid effect otherGround → ¬otherGround → (effect ↔ shmuel «shmuel-(amora)» valid improper) := by
  unfold shmuel abbahu dependency at *
  grind

theorem improprietyInsufficient (valid : Prop) (improper : Prop) (effect : Prop) (otherGround : Prop) : shmuel «shmuel-(amora)» valid improper → dependency valid effect otherGround → otherGround → effect ∧ ¬(improper → ¬valid) := by
  unfold shmuel dependency at *
  grind

end Talmud.ImpudentCourtOutcome
