import VerifiedTalmud.Catalog
/-! 2:2:1. DISPUTE The two readings exchange verdicts across the two accident cases. Use case labels, leaving the mechanism of the second case open. -/
namespace Talmud.ExileReversal
open Catalog

inductive CaseKind where | first | second deriving DecidableEq
abbrev exile (p : Option Person) (k : CaseKind) :=
  (p = some «rabi» ∧ k = .second) ∨ (p = none ∧ k = .first)

theorem opposite (k : CaseKind) : exile (some «rabi») k ↔ ¬ exile none k := by
  cases k <;> decide

theorem reversed (a b : CaseKind) :
    (exile (some «rabi») a ↔ exile none b) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem recover (p : Option Person) (h : p = some «rabi» ∨ p = none) (k : CaseKind) :
    exile p k ↔ (p = some «rabi» ↔ k = .second) := by
  rcases h with rfl|rfl <;> cases k <;> decide

end Talmud.ExileReversal
