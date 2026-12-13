import VerifiedTalmud.Catalog
/-! 15b:2–5. DISPUTE The positive remedy is performed, still open, or made impossible. The two proposed formulations differ in the middle case. -/
namespace Talmud.UnfulfilledRemedy
open Catalog

inductive State where | fulfilled | openCase | prevented deriving DecidableEq
def liable (p : Person) (s : State) :=
  if p = «rabbi-yochanan-b-napacha» then s = .prevented else s ≠ .fulfilled

theorem separation (s : State) :
    (liable «rabbi-shimon-b-lakish» s ∧ ¬liable «rabbi-yochanan-b-napacha» s) ↔ s = .openCase := by
  cases s <;> simp [liable,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem compatible (s : State) : (liable «rabbi-yochanan-b-napacha» s ↔ liable «rabbi-shimon-b-lakish» s) ↔ s ≠ .openCase := by
  cases s <;> simp [liable,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.UnfulfilledRemedy
