import VerifiedTalmud.Catalog

namespace Talmud.CompleteObservation
open Catalog

/- SOURCE: Chullin 12a:2–4.
MODELING: Rav’s reported observation standard is tested against the known expertise exception. Model a continuous observation interval and bracket the subsequent majority argument. -/

def completeObservation (p : Person) (early : Nat) (late : Nat) (start : Nat) (finish : Nat) (expert : Prop) := p=rav ∧ (expert ∨ (early≤start ∧ finish≤late))

theorem criterion (early : Nat) (late : Nat) (start : Nat) (finish : Nat) : completeObservation rav early late start finish True ∧ ¬completeObservation rav early late start finish False ↔ start<early ∨ late<finish := by
  unfold completeObservation at *
  grind

theorem consequence (early : Nat) (late : Nat) (start : Nat) (finish : Nat) (expert : Prop) (h : completeObservation rav early late start finish expert) (a : ¬expert) : finish-start≤late-early := by
  unfold completeObservation at *
  grind

end Talmud.CompleteObservation
