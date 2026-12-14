import VerifiedTalmud.Catalog

namespace Talmud.AppraisalClasses
open Catalog

/- SOURCE: Temurah 33a:8–9.
MODELING: Represent the reported reasoning for Shimon by letting the distinction between good and bad pick out altar dedications. Do not resolve the ensuing textual difficulty. -/

def criterion (p : Person) (altar : Prop) (difference : Prop) := p=rav ∧ (difference ↔ altar)

def screen (p : Person) (difference : Prop) (required : Prop) := p=«shimon-bar-yochai» ∧ (required ↔ difference)

theorem classification (altar : Prop) (difference : Prop) (required : Prop) : criterion rav altar difference → screen «shimon-bar-yochai» difference required → (required ↔ altar) := by
  unfold criterion screen at *
  grind

theorem countercaseCost (altar : Prop) (difference : Prop) (required : Prop) : required → ¬altar → ¬(criterion rav altar difference ∧ screen «shimon-bar-yochai» difference required) := by
  unfold criterion screen at *
  grind

end Talmud.AppraisalClasses
