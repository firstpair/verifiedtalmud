import VerifiedTalmud.Catalog

namespace Talmud.ThreshingFloorActs
open Catalog

/- SOURCE: Jerusalem Talmud Peah 1:5:1.
MODELING: Use the smoothing boundary for feeding in Akiva's wording and compare it with sowing and peah. The other acts have the same deadline. Only this exemption is modeled. -/

def feeding (p : Person) (moment : Nat) (finish : Nat) (feed : Prop) := p=Person.akiva ∧ feed ∧ moment<finish

def other (moment : Nat) (finish : Nat) (sow : Prop) (peah : Prop) := (sow ∨ peah) ∧ moment<finish

theorem equalDeadlines (moment : Nat) (finish : Nat) (feed : Prop) (sow : Prop) (peah : Prop) : ¬(feeding Person.akiva moment finish feed ↔ other moment finish sow peah) ↔ moment<finish ∧ ¬(feed ↔ (sow ∨ peah)) := by
  unfold feeding other at *
  grind

theorem finalTick (moment : Nat) (finish : Nat) (feed : Prop) : feed → (feeding Person.akiva moment finish feed ∧ ¬feeding Person.akiva (moment+1) finish feed ↔ moment+1=finish) := by
  unfold feeding at *
  grind

end Talmud.ThreshingFloorActs
