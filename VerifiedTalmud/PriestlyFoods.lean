import VerifiedTalmud.Catalog
/-! 81a:6. DISPUTE Compare the two initial rulings on the Israelite wife in the specified priestly marriage. -/
namespace Talmud.PriestlyFoods
open Catalog

inductive Food where | teruma | breast | thigh deriving DecidableEq
def permits (p : Person) (x : Food) := p = «rabbi-yochanan-b-napacha» ∨ (p = «rabbi-shimon-b-lakish» ∧ x = .teruma)

theorem common (x : Food) : (permits «rabbi-shimon-b-lakish» x ∧ permits «rabbi-yochanan-b-napacha» x) ↔ x = .teruma := by
  simp [permits,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem extra (x : Food) : (permits «rabbi-yochanan-b-napacha» x ∧ ¬permits «rabbi-shimon-b-lakish» x) ↔ x = .breast ∨ x = .thigh := by
  cases x <;> simp [permits,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.PriestlyFoods
