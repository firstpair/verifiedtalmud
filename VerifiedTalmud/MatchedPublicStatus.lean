import VerifiedTalmud.Catalog

namespace Talmud.MatchedPublicStatus
open Catalog

/- SOURCE: Kiddushin 75a:20–21.
MODELING: Record the asymmetric appearance that Abaye says underlies the old and new comparison. Known refers to public recognition of the respective lineages. No judgment on actual lineage follows. -/

def appearance (p : Person) (firstKnown : Prop) (secondKnown : Prop) (concern : Prop) := p=abaye ∧ (concern ↔ ¬firstKnown ∧ secondKnown)

theorem symmetricPair (firstKnown : Prop) (secondKnown : Prop) (concern : Prop) : appearance abaye firstKnown secondKnown concern → (firstKnown ↔ secondKnown) → ¬concern := by
  unfold appearance at *
  grind

theorem directionOfComparison (firstKnown : Prop) (secondKnown : Prop) (concern : Prop) : appearance abaye firstKnown secondKnown concern → concern → appearance abaye secondKnown firstKnown False ∧ ¬appearance abaye secondKnown firstKnown True := by
  unfold appearance at *
  grind

end Talmud.MatchedPublicStatus
