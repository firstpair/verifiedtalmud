import VerifiedTalmud.Catalog

namespace Talmud.DovecoteEscape
open Catalog

/- SOURCE: Chullin 139a:6–8.
MODELING: Compare exemption on escape under Rav's stated rationale with Samuel's inclusion of the maintenance case. Only the two kinds of dedication in the discussion enter. -/

def restricted (p : Person) (altar : Prop) := p=rav ∧ altar

def extended (p : Person) (altar : Prop) (maintenance : Prop) := p=«shmuel-(amora)» ∧ (altar ∨ maintenance)

theorem oneDirection (altar : Prop) (maintenance : Prop) : restricted rav altar → extended «shmuel-(amora)» altar maintenance := by
  unfold restricted extended at *
  grind

theorem distinctiveEvidence (altar : Prop) (maintenance : Prop) : extended «shmuel-(amora)» altar maintenance ∧ ¬restricted rav altar ↔ maintenance ∧ ¬altar := by
  unfold restricted extended at *
  grind

end Talmud.DovecoteEscape
