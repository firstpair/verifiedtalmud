import VerifiedTalmud.Catalog

namespace Talmud.ReadingWhileSeated
open Catalog

/- SOURCE: Megillah 21a:14.
MODELING: Isolate the public-reading posture distinction in Abahu's discussion. The comparison domain is Torah versus scroll, treating a standing reading as unobjectionable on this ground. -/

def rule (p : Person) (torah : Prop) (seated : Prop) (permitted : Prop) := p=«rabbi-abahu» ∧ (permitted ↔ ¬torah ∨ ¬seated)

theorem uncertainText (seated : Prop) : (rule «rabbi-abahu» True seated True ∧ rule «rabbi-abahu» False seated True) ↔ ¬seated := by
  unfold rule at *
  grind

theorem whatASeatReveals (torah : Prop) (seated : Prop) (permitted : Prop) : rule «rabbi-abahu» torah seated permitted → seated → (permitted ↔ ¬torah) ∧ (¬permitted ↔ torah) := by
  unfold rule at *
  grind

end Talmud.ReadingWhileSeated
