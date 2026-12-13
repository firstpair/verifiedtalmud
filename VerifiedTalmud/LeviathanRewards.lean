import VerifiedTalmud.Catalog

namespace Talmud.LeviathanRewards
open Catalog

/- SOURCE: Bava Batra 75a:6–7.
MODELING: Yohanan’s progression. Flags indicate eligibility at successive tests. Stop at the first satisfied test. The final amulet is residual. -/

def head (p : Person) (shelter : Prop) (cover : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬shelter ∧ cover

def neck (p : Person) (shelter : Prop) (cover : Prop) (necklace : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬shelter ∧ ¬cover ∧ necklace

def amulet (shelter : Prop) (cover : Prop) (necklace : Prop) := ¬shelter ∧ ¬cover ∧ ¬necklace

theorem middleLevels (shelter : Prop) (cover : Prop) (necklace : Prop) : head «rabbi-yochanan-b-napacha» shelter cover ∨ neck «rabbi-yochanan-b-napacha» shelter cover necklace ↔ ¬shelter ∧ (cover ∨ necklace) := by
  unfold head neck at *
  grind

theorem terminalOutcome (shelter : Prop) (cover : Prop) (necklace : Prop) : ¬shelter → (amulet shelter cover necklace ↔ ¬head «rabbi-yochanan-b-napacha» shelter cover ∧ ¬neck «rabbi-yochanan-b-napacha» shelter cover necklace) := by
  unfold head neck amulet at *
  grind

end Talmud.LeviathanRewards
