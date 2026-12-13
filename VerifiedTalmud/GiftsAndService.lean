import VerifiedTalmud.Catalog

namespace Talmud.GiftsAndService
open Catalog

/- SOURCE: Chullin 132b:15.
MODELING: Compare Rav Hisda's challenged expertise requirement with Rabbi Shimon's recognition requirement for the priestly service. Count distinct gifts known out of twenty-four. These are individual tests, not sufficient qualifications. -/

def expert (p : Person) (known : Nat) := p=«rav-chisda» ∧ 24≤known

def recognition (p : Person) (acknowledges : Prop) := p=«shimon-bar-yochai» ∧ acknowledges

theorem contestedExclusion (known : Nat) (acknowledges : Prop) : known≤24 → (recognition «shimon-bar-yochai» acknowledges ∧ ¬expert «rav-chisda» known ↔ acknowledges ∧ 1≤24-known) := by
  unfold expert recognition at *
  grind

theorem lastMissingGift (known : Nat) (acknowledges : Prop) : recognition «shimon-bar-yochai» acknowledges → (¬expert «rav-chisda» known ∧ expert «rav-chisda» (known+1) ↔ known=23) := by
  unfold expert recognition at *
  grind

end Talmud.GiftsAndService
