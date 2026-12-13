import VerifiedTalmud.Catalog

namespace Talmud.CoarseCollection
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 4:1:6.
MODELING: Compare the Sabbatical collection permission by ownership and size with its exclusion on intermediate festival days. Treat the closing concern about motive separately. -/

def allowed (own : Prop) (coarse : Prop) (festival : Prop) := ¬festival ∧ (¬own ∨ coarse)

theorem sizeTest (own : Prop) (festival : Prop) : ¬(allowed own True festival ↔ allowed own False festival) ↔ own ∧ ¬festival := by
  unfold allowed at *
  grind

theorem independenceOfOwnership (own : Prop) (coarse : Prop) (festival : Prop) : coarse → ((allowed own coarse festival ↔ ¬festival) ∧ (allowed False coarse festival ↔ allowed True coarse festival)) := by
  unfold allowed at *
  grind

end Talmud.CoarseCollection
