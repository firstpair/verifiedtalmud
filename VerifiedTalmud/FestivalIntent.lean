import VerifiedTalmud.Catalog
/-! 5:4:1. DISPUTE Shimon’s distinctions for the fourteenth and the festival, assuming leaven is present. -/
namespace Talmud.FestivalIntent
open Catalog

inductive Kind where | paschal | sin | other deriving DecidableEq
def liable (p : Person) (k : Kind) (festival proper : Bool) :=
  p = «shimon-bar-yochai» ∧ match k with
  | .paschal => festival ≠ proper
  | .sin => festival = true ∧ proper = true
  | .other => festival = true

theorem reversal (k : Kind) (proper : Bool) :
    (liable «shimon-bar-yochai» k true proper ↔ ¬liable «shimon-bar-yochai» k false proper) ↔
    k ≠ .sin ∨ proper = true := by
  cases k <;> cases proper <;> simp [liable]

theorem fourteen (k : Kind) (proper : Bool) :
    liable «shimon-bar-yochai» k false proper ↔ k = .paschal ∧ proper = true := by
  cases k <;> cases proper <;> simp [liable]

theorem indifferent (k : Kind) :
    (liable «shimon-bar-yochai» k true true ↔ liable «shimon-bar-yochai» k true false) ↔ k = .other := by
  cases k <;> simp [liable]

end Talmud.FestivalIntent
