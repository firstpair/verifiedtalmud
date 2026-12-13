import VerifiedTalmud.Catalog

namespace Talmud.DecreeJudgeSupport
open Catalog

/- SOURCE: Ketubot 105a:7.
MODELING: Rav Yehuda's report in Rav Asi's name sets the baseline at ninety-nine maneh. Model the explanation of insufficiency by enough additional pay to cover need with no increase otherwise. No minimal increase is stipulated. -/

def salary (p : Person) (need : Nat) (base : Nat) (supplement : Nat) (total : Nat) := p=«rav-yehudah-b-yechezkel» ∧ base=99 ∧ total=base+supplement ∧ need≤total ∧ (need≤base → supplement=0)

theorem reasonForIncrease (need : Nat) (base : Nat) (supplement : Nat) (total : Nat) : salary «rav-yehudah-b-yechezkel» need base supplement total → (99<total ↔ 99<need) := by
  unfold salary at *
  grind

theorem minimumIncrement (need : Nat) (base : Nat) (supplement : Nat) (total : Nat) : salary «rav-yehudah-b-yechezkel» need base supplement total → base<need → need-base≤supplement ∧ (supplement=need-base ↔ total=need) := by
  unfold salary at *
  grind

end Talmud.DecreeJudgeSupport
