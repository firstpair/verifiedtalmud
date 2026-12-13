import VerifiedTalmud.Catalog

namespace Talmud.AgencyAndMinors
open Catalog

/- SOURCE: Kiddushin 42a:6.
MODELING: Test the proposed derivation from tribal representation against the objection that minors cannot appoint ordinary agents. Distinct individuals are counted once. -/

def tribal (p : Person) (minors : Nat) (adults : Nat) (represented : Nat) := p=rav ∧ represented=minors+adults

def agency (adults : Nat) (represented : Nat) := represented≤adults

theorem failurePoint (minors : Nat) (adults : Nat) (represented : Nat) : tribal rav minors adults represented → (agency adults represented ↔ minors=0) := by
  unfold tribal agency at *
  grind

theorem necessarySupplement (minors : Nat) (adults : Nat) (represented : Nat) : tribal rav minors adults represented → ∀ extra, represented≤adults+extra → minors≤extra := by
  unfold tribal at *
  grind

end Talmud.AgencyAndMinors
