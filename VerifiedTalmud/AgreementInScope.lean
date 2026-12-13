import VerifiedTalmud.Catalog

namespace Talmud.AgreementInScope
open Catalog

/- SOURCE: Bava Kamma 59a:14.
MODELING: Abaye reports agreement on the point under comparison. Common marks the case to which that report extends. Test the limits of using a local agreement to assert broader agreement, leaving the unfinished comparison open. -/

def report (p : Person) (common : Prop) (shimon : Prop) (others : Prop) := p=abaye ∧ (common → (shimon ↔ others))

def extension (common : Prop) (shimon : Prop) (others : Prop) (expanded : Prop) := (common ∨ expanded) → (shimon ↔ others)

theorem counterexampleConditions (common : Prop) (shimon : Prop) (others : Prop) (expanded : Prop) : report abaye common shimon others ∧ ¬extension common shimon others expanded ↔ expanded ∧ ¬common ∧ ¬(shimon ↔ others) := by
  unfold report extension at *
  grind

theorem determinateTransfer (common : Prop) (shimon : Prop) : ¬(report abaye common shimon True ↔ report abaye common shimon False) ↔ common := by
  unfold report at *
  grind

end Talmud.AgreementInScope
