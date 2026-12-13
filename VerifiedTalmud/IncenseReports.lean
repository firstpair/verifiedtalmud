import VerifiedTalmud.Catalog

namespace Talmud.IncenseReports
open Catalog

/- SOURCE: Beitzah 22b:9–14.
MODELING: The initial and corrected reports about incense are alternatives. Use none for the sages and a positive flag for enjoyment of the scent rather than perfuming clothing. -/

def permits (p : Option Person) (corrected scent : Prop) :=
  (corrected ∧ scent ∧ p=some «rabban-gamliel») ∨ (¬corrected ∧ (scent ∨ p=some «rabban-gamliel»))

theorem dispute (c s : Prop) : (permits (some «rabban-gamliel») c s ∧ ¬permits none c s) ↔ (c ↔ s) := by
  unfold permits
  grind

theorem effect (s : Prop) : (permits (some «rabban-gamliel») False s ∧ ¬permits (some «rabban-gamliel») True s) ↔ ¬(permits none False s ∧ ¬permits none True s) := by
  unfold permits
  grind

end Talmud.IncenseReports
