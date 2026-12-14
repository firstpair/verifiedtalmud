import VerifiedTalmud.Catalog

namespace Talmud.LeavenCombination
open Catalog

/- SOURCE: Avodah Zarah 68b:8–9.
MODELING: Test Shimon's noncombination as an independent threshold for prohibited leaven. Assume additive contributions for the competing screen only. -/

def alone (p : Person) (forbidden : Nat) (threshold : Nat) := p=«shimon-bar-yochai» ∧ threshold≤forbidden

def combined (allowed : Nat) (forbidden : Nat) (threshold : Nat) := threshold≤allowed+forbidden

theorem decisiveContribution (allowed : Nat) (forbidden : Nat) (threshold : Nat) : combined allowed forbidden threshold ∧ ¬alone «shimon-bar-yochai» forbidden threshold ↔ 0<threshold-forbidden ∧ threshold-forbidden≤allowed := by
  unfold alone combined at *
  grind

theorem monotonicityOfDisagreement (allowed : Nat) (forbidden : Nat) (threshold : Nat) : combined allowed forbidden threshold → ¬alone «shimon-bar-yochai» forbidden threshold → ∀ n : Nat, combined (allowed+n) forbidden threshold ∧ ¬alone «shimon-bar-yochai» forbidden threshold := by
  unfold alone combined at *
  grind

end Talmud.LeavenCombination
