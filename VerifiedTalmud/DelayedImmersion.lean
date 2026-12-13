import VerifiedTalmud.Catalog

namespace Talmud.DelayedImmersion
open Catalog

/- SOURCE: Niddah 43a:18–19.
MODELING: Rava leaves the effect of retainability unresolved. Assume separation before immersion and compare separation versus exit, using strict precedence only. -/

def delayedImmersion (p : Person) (detached : Nat) (immersed : Nat) (exited : Nat) := p=rava ∧ (detached<immersed ∧ immersed≤exited)

theorem criterion (detached : Nat) (immersed : Nat) (exited : Nat) (h : delayedImmersion rava detached immersed exited) : detached<exited := by
  unfold delayedImmersion at *
  grind

theorem consequence (detached : Nat) (exited : Nat) : delayedImmersion rava detached exited exited ↔ detached<exited := by
  unfold delayedImmersion at *
  grind

end Talmud.DelayedImmersion
