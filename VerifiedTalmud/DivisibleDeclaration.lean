import VerifiedTalmud.Catalog

namespace Talmud.DivisibleDeclaration
open Catalog

/- SOURCE: Gittin 8b:7–10.
MODELING: Separate the inferential steps in Abaye’s first and revised responses from which premise he accepts. Rava’s case is independent freedom without estate transfer. -/

def forward (p : Person) (freedom : Prop) (estate : Prop) := p=abaye ∧ (freedom → estate)

def backward (p : Person) (freedom : Prop) (estate : Prop) := p=abaye ∧ (¬estate → ¬freedom)

def split (p : Person) (freedom : Prop) (estate : Prop) := p=rava ∧ freedom ∧ ¬estate

theorem sameDependency (freedom : Prop) (estate : Prop) : forward abaye freedom estate ↔ backward abaye freedom estate := by
  unfold forward backward at *
  grind

theorem exactCounterexample (freedom : Prop) (estate : Prop) : split rava freedom estate ↔ ¬forward abaye freedom estate ∧ ¬backward abaye freedom estate := by
  unfold forward backward split at *
  grind

end Talmud.DivisibleDeclaration
