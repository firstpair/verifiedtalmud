import VerifiedTalmud.Catalog

namespace Talmud.ExampleBarrier
open Catalog

/- SOURCE: Bekhorot 44b:3.
MODELING: Shmuel’s father objects to treating a privately available accommodation as compulsory precedent. Distinguish ability to comply from obligation, without giving health guidance. -/

def exampleBarrier (p : Person) (precedent : Prop) (universal : Prop) (access : Prop) := p=«shmuel-(amora)» ∧ ((precedent → universal) ∧ (universal → access))

theorem criterion (precedent : Prop) (universal : Prop) (access : Prop) (h : exampleBarrier «shmuel-(amora)» precedent universal access) (a : ¬access) : ¬precedent := by
  unfold exampleBarrier at *
  grind

theorem consequence (universal : Prop) (access : Prop) : exampleBarrier «shmuel-(amora)» True universal access ↔ universal ∧ access := by
  unfold exampleBarrier at *
  grind

end Talmud.ExampleBarrier
