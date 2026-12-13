import VerifiedTalmud.Catalog

namespace Talmud.ReleaseChannels
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:3:1.
MODELING: Money denotes the monetary route and its negation a document. For money require outside funds, separating funding from delivery. -/

def meir (p : Person) (money : Prop) (selfAct : Prop) (othersFunds : Prop) := p=«rabbi-meir» ∧ ((money ∧ othersFunds ∧ ¬selfAct) ∨ (¬money ∧ selfAct))

def others (money : Prop) (othersFunds : Prop) := ¬money ∨ othersFunds

theorem extraChannels (money : Prop) (selfAct : Prop) (othersFunds : Prop) : others money othersFunds ∧ ¬meir «rabbi-meir» money selfAct othersFunds ↔ (money ∧ othersFunds ∧ selfAct) ∨ (¬money ∧ ¬selfAct) := by
  unfold meir others at *
  grind

theorem roleSensitivity (money : Prop) (othersFunds : Prop) : others money othersFunds → ¬(meir «rabbi-meir» money True othersFunds ↔ meir «rabbi-meir» money False othersFunds) := by
  unfold meir others at *
  grind

end Talmud.ReleaseChannels
