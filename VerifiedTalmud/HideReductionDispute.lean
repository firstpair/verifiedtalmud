import VerifiedTalmud.Catalog

namespace Talmud.HideReductionDispute
open Catalog

/- SOURCE: Chullin 123b:14–15.
MODELING: Compare the immediate purity test with the stated below-five threshold, assuming the hide was actually reduced. Use Lakish's distinction to separate the irregular edge case from the repair objection. -/

def immediate (p : Person) (cut : Prop) := p=«rabbi-yehudah-b-ilai» ∧ cut

def threshold (width : Nat) (cut : Prop) := cut ∧ width<5

def repair (p : Person) (straight : Prop) := p=«rabbi-shimon-b-lakish» ∧ straight

theorem disagreementRemains (width : Nat) (cut : Prop) (straight : Prop) : immediate «rabbi-yehudah-b-ilai» cut ∧ ¬threshold width cut ∧ ¬repair «rabbi-shimon-b-lakish» straight ↔ cut ∧ 5≤width ∧ ¬straight := by
  unfold immediate threshold repair at *
  grind

theorem boundaryChange (width : Nat) (cut : Prop) : cut → (¬threshold width cut ∧ threshold (width-1) cut ↔ width=5) := by
  unfold threshold at *
  grind

end Talmud.HideReductionDispute
