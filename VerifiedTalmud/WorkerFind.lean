import VerifiedTalmud.Catalog

namespace Talmud.WorkerFind
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:6:4.
MODELING: Keep the worker case separate from the general dispute. ByProxy stipulates that employer title depends on effective acquisition for another. -/

def challenge (p : Person) (acquired : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬acquired

def link (acquired : Prop) (employer : Prop) (byProxy : Prop) := byProxy ∧ employer → acquired

theorem employmentException (acquired : Prop) (employer : Prop) (byProxy : Prop) : challenge «rabbi-shimon-b-lakish» acquired → link acquired employer byProxy → employer → ¬byProxy := by
  unfold challenge link at *
  grind

theorem requiredDistinction (acquired : Prop) (employer : Prop) (byProxy : Prop) : challenge «rabbi-shimon-b-lakish» acquired → (¬link acquired employer byProxy ↔ employer ∧ byProxy) := by
  unfold challenge link at *
  grind

end Talmud.WorkerFind
