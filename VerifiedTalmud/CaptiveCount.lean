import VerifiedTalmud.Catalog

namespace Talmud.CaptiveCount
open Catalog

/- SOURCE: Gittin 57b:12–13.
MODELING: Use only the reported total and existence of both groups. Leave alternative chains of transmission open. No historical distribution is presumed. -/

def account (girls : Nat) (boys : Nat) := girls+boys=400 ∧ 0<girls ∧ 0<boys

theorem largestPossibleGroup (girls : Nat) (boys : Nat) : account girls boys → girls≤399 ∧ boys≤399 ∧ (200≤girls ∨ 200≤boys) := by
  unfold account at *
  grind

theorem balanceCondition (girls : Nat) (boys : Nat) : account girls boys → (girls≥200 ∧ boys≥200 ↔ girls=boys) := by
  unfold account at *
  grind

end Talmud.CaptiveCount
