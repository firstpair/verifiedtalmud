import VerifiedTalmud.Catalog

namespace Talmud.UnfamiliarStudy
open Catalog

/- SOURCE: Taanit 30a:12.
MODELING: Limit Yehuda's comparison to reading. The explicit exceptions concern Job, lamentations and the bad passages in Jeremiah. Novelty alone does not establish an exception. -/

def test (p : Person) (job : Prop) (lament : Prop) (harsh : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (allowed ↔ job ∨ lament ∨ harsh)

theorem unfamiliarityIsInsufficient (unfamiliar : Prop) (job : Prop) (lament : Prop) (harsh : Prop) (allowed : Prop) : test «rabbi-yehudah-b-ilai» job lament harsh allowed → unfamiliar → ¬job → ¬lament → allowed → harsh := by
  unfold test at *
  grind

theorem noveltyShortcut (unfamiliar : Prop) (job : Prop) (lament : Prop) (harsh : Prop) (allowed : Prop) : test «rabbi-yehudah-b-ilai» job lament harsh allowed → (¬(allowed ↔ unfamiliar ∨ job ∨ lament ∨ harsh) ↔ unfamiliar ∧ ¬job ∧ ¬lament ∧ ¬harsh) := by
  unfold test at *
  grind

end Talmud.UnfamiliarStudy
