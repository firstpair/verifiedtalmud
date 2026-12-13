import VerifiedTalmud.Catalog

namespace Talmud.InstructionScope
open Catalog

/- SOURCE: Sanhedrin 87a:8–9.
MODELING: Compare only the textual scope requirements in Judah’s and Shimon’s readings. -/

def limited (p : Person) (written : Prop) (taught : Prop) (deviation : Prop) := p=«rabbi-yehudah-b-ilai» ∧ deviation ∧ written ∧ taught

def broad (p : Person) (deviation : Prop) := p=«shimon-bar-yochai» ∧ deviation

theorem exactDifference (written : Prop) (taught : Prop) (deviation : Prop) : broad «shimon-bar-yochai» deviation ∧ ¬limited «rabbi-yehudah-b-ilai» written taught deviation ↔ deviation ∧ (¬written ∨ ¬taught) := by
  unfold limited broad at *
  grind

theorem scopeAgreement (written : Prop) (taught : Prop) (deviation : Prop) : written → taught → (limited «rabbi-yehudah-b-ilai» written taught deviation ↔ broad «shimon-bar-yochai» deviation) := by
  unfold limited broad at *
  grind

end Talmud.InstructionScope
