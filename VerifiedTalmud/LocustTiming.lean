import VerifiedTalmud.Catalog

namespace Talmud.LocustTiming
open Catalog

/- SOURCE: Taanit 21b:9.
MODELING: Test a loss prerequisite against Yehuda's decree on arrival despite no reported current loss. No prediction of actual future loss. -/

def incident (p : Person) (present : Prop) (currentLoss : Prop) (fast : Prop) := p=«rav-yehudah-b-yechezkel» ∧ present ∧ ¬currentLoss ∧ fast

def required (currentLoss : Prop) (fast : Prop) := fast → currentLoss

theorem counterexample (present : Prop) (currentLoss : Prop) (fast : Prop) : incident «rav-yehudah-b-yechezkel» present currentLoss fast → ¬required currentLoss fast := by
  unfold incident required at *
  grind

theorem allowingAnticipation (present : Prop) (currentLoss : Prop) (fast : Prop) : incident «rav-yehudah-b-yechezkel» present currentLoss fast → ∀ risk : Prop, ((fast → currentLoss ∨ risk) ↔ risk) := by
  unfold incident at *
  grind

end Talmud.LocustTiming
