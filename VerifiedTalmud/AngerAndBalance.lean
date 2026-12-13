import VerifiedTalmud.Catalog

namespace Talmud.AngerAndBalance
open Catalog

/- SOURCE: Nedarim 22b:2.
MODELING: Use Nahman bar Yitzhak's strict comparison as a one-way moral inference. The counts only encode order. -/

def report (p : Person) (sins : Nat) (merits : Nat) (angry : Prop) := p=«rav-nahman-b-yitzhak» ∧ (angry → merits<sins)

theorem lowerBound (sins : Nat) (merits : Nat) (angry : Prop) : report «rav-nahman-b-yitzhak» sins merits angry → sins≤merits → ¬angry := by
  unfold report at *
  grind

theorem marginOfChange (sins : Nat) (merits : Nat) (angry : Prop) : report «rav-nahman-b-yitzhak» sins merits angry → angry → ∀ n : Nat, (report «rav-nahman-b-yitzhak» sins (merits+n) angry ↔ n<sins-merits) := by
  unfold report at *
  grind

end Talmud.AngerAndBalance
