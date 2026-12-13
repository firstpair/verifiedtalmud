import VerifiedTalmud.Catalog
/-! 3:1:1–2. EXTENSION Follow the principal when distributing the additional payment. Compare actual payment with an undertaking to pay. Only the identified later speakers are used. -/
namespace Talmud.DepositUndertaking
open Catalog

inductive Stage where | sworn | undertaken | paid deriving DecidableEq
abbrev asPaid (p : Person) (s : Stage) :=
  s = .paid ∨ (s = .undertaken ∧ (p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-elazar-b-pedat» ∨ p = «rabbi-yose-b-chanina»))

def receives (source view : Person) (s : Stage) :=
  source = «rabbi-yonah» ∧ asPaid view s

theorem concurrence (s : Stage) :
    (receives «rabbi-yonah» «rabbi-yochanan-b-napacha» s ↔ receives «rabbi-yonah» «rabbi-elazar-b-pedat» s) ∧
    (receives «rabbi-yonah» «rabbi-yochanan-b-napacha» s ↔ receives «rabbi-yonah» «rabbi-yose-b-chanina» s) := by
  unfold receives
  cases s <;> decide

theorem additional (s : Stage) :
    (receives «rabbi-yonah» «rabbi-yochanan-b-napacha» s ∧ s ≠ .paid) ↔ s = .undertaken := by
  unfold receives
  cases s <;> decide

theorem follows (p : Person) (h : p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-elazar-b-pedat» ∨ p = «rabbi-yose-b-chanina») :
    receives «rabbi-yonah» p .undertaken ∧ ¬receives «rabbi-yonah» p .sworn := by
  unfold receives
  rcases h with rfl|rfl|rfl <;> decide

end Talmud.DepositUndertaking
