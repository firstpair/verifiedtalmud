import VerifiedTalmud.Catalog

namespace Talmud.ConditionPriority
open Catalog

/- SOURCE: Bava Metzia 94a:7.
MODELING: Test Meir’s ordering condition in isolation on positions in an utterance. Ignore conditions failing other requirements. -/

def good (p : Person) (clause : Nat) (act : Nat) := p=«rabbi-meir» ∧ clause<act

theorem interposedMaterial (clause : Nat) (act : Nat) (delay : Nat) : good «rabbi-meir» clause act → (good «rabbi-meir» (clause+delay) act ↔ delay<act-clause) := by
  unfold good at *
  grind

theorem recoverablePriority (clause : Nat) (act : Nat) (delay : Nat) : ¬good «rabbi-meir» clause act → (good «rabbi-meir» clause (act+delay) ↔ clause-act<delay) := by
  unfold good at *
  grind

end Talmud.ConditionPriority
