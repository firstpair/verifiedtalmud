import VerifiedTalmud.Catalog

namespace Talmud.DoubtLocation
open Catalog

/- SOURCE: Niddah 17b:9.
MODELING: Abaye contrasts a concern yielding doubt on either side with a presumption separating the inner and outer cases. Model the two definite outcomes. -/

def doubtLocation (p : Person) (concern : Prop) (inside : Prop) (impure : Prop) (pure : Prop) := p=abaye ∧ ((impure ↔ ¬concern ∧ inside) ∧ (pure ↔ ¬concern ∧ ¬inside))

theorem criterion (concern : Prop) (inside : Prop) (impure : Prop) (pure : Prop) (h : doubtLocation abaye concern inside impure pure) : (¬impure ∧ ¬pure) ↔ concern := by
  unfold doubtLocation at *
  grind

theorem consequence (concern : Prop) (inside : Prop) (impure : Prop) (pure : Prop) : doubtLocation abaye concern inside impure pure ↔ doubtLocation abaye concern (¬inside) pure impure := by
  unfold doubtLocation at *
  grind

end Talmud.DoubtLocation
