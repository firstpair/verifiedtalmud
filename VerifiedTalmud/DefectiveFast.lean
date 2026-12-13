import VerifiedTalmud.Catalog

namespace Talmud.DefectiveFast
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:1:17.
MODELING: Test the clarification of Rav's report as a one-way rebuke of improper fasts. The recipient's question about current practice does not supply a fact of irregularity. -/

def warning (p : Person) (observed : Prop) (regular : Prop) (rebuked : Prop) := p=rav ∧ (observed → ¬regular → rebuked)

theorem acquittalTest (observed : Prop) (regular : Prop) (rebuked : Prop) : warning rav observed regular rebuked → observed → ¬rebuked → regular := by
  unfold warning at *
  grind

theorem noBlanketExclusion (observed : Prop) (regular : Prop) : regular → warning rav observed regular True ∧ warning rav observed regular False := by
  unfold warning at *
  grind

end Talmud.DefectiveFast
