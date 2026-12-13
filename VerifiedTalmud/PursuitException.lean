import VerifiedTalmud.Catalog

namespace Talmud.PursuitException
open Catalog

/- SOURCE: Bava Kamma 113b:19–20.
MODELING: Rava’s location contrast qualified by Ravina’s exception. Do not choose between namesakes for Ravina. -/

def baseline (p : Person) (outside : Prop) := p=rava ∧ outside

def qualified (outside : Prop) (pursuit : Prop) := outside ∧ ¬pursuit

theorem override (outside : Prop) (pursuit : Prop) : baseline rava outside ∧ ¬qualified outside pursuit ↔ outside ∧ pursuit := by
  unfold baseline qualified at *
  grind

theorem reconstructConcern (outside : Prop) (pursuit : Prop) : baseline rava outside → (¬qualified outside pursuit ↔ pursuit) := by
  unfold baseline qualified at *
  grind

end Talmud.PursuitException
