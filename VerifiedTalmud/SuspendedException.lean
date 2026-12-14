import VerifiedTalmud.Catalog

namespace Talmud.SuspendedException
open Catalog

/- SOURCE: Eruvin 16b:20.
MODELING: Use Rav’s reply to Tavla as a necessary condition on the suspended-partition exception. An ordinary ruin is assumed outside the water setting. -/

def reply (p : Person) (water : Prop) (permits : Prop) := p=rav ∧ (permits → water)

def ordinary (water : Prop) (ruin : Prop) := ruin → ¬water

theorem excludedSetting (water : Prop) (ruin : Prop) (permits : Prop) : ordinary water ruin → reply rav water permits → ruin → ¬permits := by
  unfold reply ordinary at *
  grind

theorem noSufficientCondition  : reply rav True True ∧ reply rav True False ∧ ¬reply rav False True := by
  unfold reply at *
  grind

end Talmud.SuspendedException
