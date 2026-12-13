import VerifiedTalmud.Catalog

namespace Talmud.RulingAndScope
open Catalog

/- SOURCE: Yevamot 108a:5–8.
MODELING: Separate the inference of disagreement from Shmuel's ruling and the still-open question of prior marital status. Limited means only prior betrothal is covered. -/

def report (p : Person) (ruling : Prop) (disagrees : Prop) := p=«shmuel-(amora)» ∧ ruling ∧ (ruling → disagrees)

def coverage (fullMarriage : Prop) (limited : Prop) := ¬fullMarriage ∨ ¬limited

theorem uncontestedScope (ruling : Prop) (disagrees : Prop) (fullMarriage : Prop) : report «shmuel-(amora)» ruling disagrees → ¬fullMarriage → disagrees ∧ coverage fullMarriage True ∧ coverage fullMarriage False := by
  unfold report coverage at *
  grind

theorem discriminatingPriorStatus (ruling : Prop) (disagrees : Prop) (fullMarriage : Prop) : report «shmuel-(amora)» ruling disagrees → (¬(coverage fullMarriage True ↔ coverage fullMarriage False) ↔ fullMarriage) := by
  unfold report coverage at *
  grind

end Talmud.RulingAndScope
