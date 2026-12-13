import VerifiedTalmud.Catalog
/-! 6:5:1. Compare only the loss of elapsed days and the presence of exceptions. The Mishnah gives no named speaker. -/
namespace Talmud.NazirSeverityOrder
open Catalog

inductive Act where | impurity | shaving | vine deriving DecidableEq
def lost (n : Nat) : Act → Nat
  | .impurity => n
  | .shaving => min n 30
  | .vine => 0
def exception (a : Act) := a ≠ .vine
theorem gap (n : Nat) : lost n .shaving < lost n .impurity ↔ 30 < n := by
  simp [lost]; omega
theorem unique (n : Nat) (h : 0 < n) (a : Act) : (lost n a = 0 ↔ ¬ exception a) := by
  cases a <;> simp [exception,lost] <;> omega
theorem difference (n : Nat) : lost n .impurity - lost n .shaving = n - 30 := by
  simp [lost]; omega

end Talmud.NazirSeverityOrder
