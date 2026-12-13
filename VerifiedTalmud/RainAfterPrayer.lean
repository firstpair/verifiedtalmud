import VerifiedTalmud.Catalog

namespace Talmud.RainAfterPrayer
open Catalog

/- SOURCE: Taanit 24b:10.
MODELING: Use the order of Pappa's fast, porridge, renewed appeal, remark and eventual rain. Strict steps model narrated order, not measured durations or causal efficacy. -/

def sequence (p : Person) (fast : Nat) (meal : Nat) (appeal : Nat) (remark : Nat) (rain : Nat) := p=«rav-pappa» ∧ fast<meal ∧ meal<appeal ∧ appeal<remark ∧ remark<rain

theorem firstOpportunities (fast : Nat) (meal : Nat) (appeal : Nat) (remark : Nat) (rain : Nat) : sequence «rav-pappa» fast meal appeal remark rain → fast+4≤rain ∧ appeal+2≤rain := by
  unfold sequence at *
  grind

theorem tightSequence (fast : Nat) (meal : Nat) (appeal : Nat) (remark : Nat) (rain : Nat) : sequence «rav-pappa» fast meal appeal remark rain → rain=fast+4 → meal=fast+1 ∧ appeal=fast+2 ∧ remark=fast+3 := by
  unfold sequence at *
  grind

end Talmud.RainAfterPrayer
