import VerifiedTalmud.Catalog
/-! 3:4:1–2. INTERPRETATION Compare two readings of the House of Shammai on mistaken dedication. The label Yose of Zevida for the unqualified Jerusalem speaker is provisional. -/
namespace Talmud.DedicationError
open Catalog

inductive Mistake where | expression | circumstance deriving DecidableEq
abbrev effective (p : Person) (e : Mistake) :=
  e = .circumstance ∨ p = «rabbi-yirmeyah»

theorem scope (e : Mistake) :
    (effective «rabbi-yirmeyah» e ∧ ¬effective «rabbi-yose-b-zevida» e) ↔ e = .expression := by
  cases e <;> decide

theorem consensus (p : Person) (h : p = «rabbi-yirmeyah» ∨ p = «rabbi-yose-b-zevida») :
    (¬effective p .expression) ↔ p = «rabbi-yose-b-zevida» := by
  rcases h with rfl|rfl <;> decide

end Talmud.DedicationError
