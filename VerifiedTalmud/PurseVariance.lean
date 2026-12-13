import VerifiedTalmud.Catalog

namespace Talmud.PurseVariance
open Catalog

/- SOURCE: Sanhedrin 30b:24–25.
MODELING: Consider exactly purse and coin color discrepancies in otherwise sound monetary evidence. Compare a broad extension of Rav Yehuda’s rule with Rava’s qualification. -/

def broad (p : Person) (purse : Prop) (coin : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (purse ∨ coin)

def narrow (p : Person) (purse : Prop) (coin : Prop) := p=rava ∧ purse ∧ ¬coin

theorem disagreementLocus (purse : Prop) (coin : Prop) : broad «rav-yehudah-b-yechezkel» purse coin ∧ ¬narrow rava purse coin ↔ coin := by
  unfold broad narrow at *
  grind

theorem concordantCase (purse : Prop) (coin : Prop) : narrow rava purse coin → broad «rav-yehudah-b-yechezkel» purse coin ∧ narrow rava True coin := by
  unfold broad narrow at *
  grind

end Talmud.PurseVariance
