import VerifiedTalmud.Catalog

namespace Talmud.AttendantTwoRisks
open Catalog

/- SOURCE: Chullin 107b:9.
MODELING: For a guest giving bread to the attendant, keep the cup risk separate from the additional restriction on direct feeding of an unwashed attendant. Test only these two bars. -/

def cup (servantCup : Prop) (hostCup : Prop) := servantCup ∨ hostCup

def allowed (servantCup : Prop) (hostCup : Prop) (washed : Prop) (direct : Prop) := ¬(servantCup ∨ hostCup) ∧ (direct → washed)

theorem clearingTheCups (servantCup : Prop) (hostCup : Prop) (washed : Prop) (direct : Prop) : ¬cup servantCup hostCup → (¬allowed servantCup hostCup washed direct ↔ direct ∧ ¬washed) := by
  unfold cup allowed at *
  grind

theorem whenWashingChangesTheAnswer (servantCup : Prop) (hostCup : Prop) (direct : Prop) : ¬(allowed servantCup hostCup True direct ↔ allowed servantCup hostCup False direct) ↔ direct ∧ ¬cup servantCup hostCup := by
  unfold cup allowed at *
  grind

end Talmud.AttendantTwoRisks
