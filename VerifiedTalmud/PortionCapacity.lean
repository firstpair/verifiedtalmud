import VerifiedTalmud.Catalog

namespace Talmud.PortionCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:5:1–2.
MODELING: Nathan’s one-offering argument. Express capacity in whole olive-sized portions and require one per participant on the rival reading. Test incompatibility with universal individual consumption. -/

def shortfall (p : Person) (people : Nat) (available : Nat) := p=«rabbi-natan-habavli» ∧ (available<people)

theorem criterion (people : Nat) (available : Nat) (n : Nat) : shortfall «rabbi-natan-habavli» (people+n) (available+n) ↔ shortfall «rabbi-natan-habavli» people available := by
  unfold shortfall at *
  grind

theorem consequence (people : Nat) (available : Nat) : shortfall «rabbi-natan-habavli» people available ∧ ¬shortfall «rabbi-natan-habavli» people (available+1) ↔ people=available+1 := by
  unfold shortfall at *
  grind

end Talmud.PortionCapacity
