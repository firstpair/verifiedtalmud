import VerifiedTalmud.Catalog

namespace Talmud.LeviteMovableDedication
open Catalog

/- SOURCE: Arakhin 28a:13–15.
MODELING: Treat lands as a count and goods as presence of movables in an otherwise eligible lot. Test whether any part is dedicable under Yehuda's analogy and the proposed restricted reading of Shimon. -/

def ineligible (p : Person) (lands : Nat) (goods : Prop) (levite : Prop) := p=«rabbi-yehudah-b-ilai» ∧ levite ∧ (0<lands ∨ goods)

def available (p : Person) (goods : Prop) (levite : Prop) := p=«shimon-bar-yochai» ∧ levite ∧ goods

theorem mixedEstate (lands : Nat) (goods : Prop) (levite : Prop) : 0<lands → (ineligible «rabbi-yehudah-b-ilai» lands goods levite ∧ available «shimon-bar-yochai» goods levite ↔ levite ∧ goods) := by
  unfold ineligible available at *
  grind

theorem noOpening (lands : Nat) (goods : Prop) (levite : Prop) : ineligible «rabbi-yehudah-b-ilai» lands goods levite ∧ ¬available «shimon-bar-yochai» goods levite ↔ levite ∧ 0<lands ∧ ¬goods := by
  unfold ineligible available at *
  grind

end Talmud.LeviteMovableDedication
