import VerifiedTalmud.Catalog

namespace Talmud.BasinComparison
open Catalog

/- SOURCE: Zevachim 22a:4–8.
MODELING: Model Abaye's proposed inference by a monotone priority from plain vessel to anointed base. Mar Zutra challenges it with the additional dimension of usable interior. The countermodel tests the inference rather than permitting a plain vessel against the verse. -/

def transfer (p : Person) (anointed : Prop) (eligible : Prop) := p=abaye ∧ (eligible → anointed)

def byUse (usable : Prop) (eligible : Prop) := eligible ↔ usable

def twoFactors (anointed : Prop) (usable : Prop) (eligible : Prop) := eligible ↔ anointed ∧ usable

theorem comparisonFailsOnInteriorAlone  : byUse False False ∧ transfer abaye True False ∧ byUse True True ∧ ¬transfer abaye False True := by
  unfold transfer byUse at *
  grind

theorem bothDistinctionsPreserved (anointed : Prop) (usable : Prop) (eligible : Prop) : twoFactors anointed usable eligible → transfer abaye anointed eligible ∧ ((anointed ∧ ¬eligible) ↔ anointed ∧ ¬usable) := by
  unfold transfer twoFactors at *
  grind

end Talmud.BasinComparison
