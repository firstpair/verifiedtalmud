import VerifiedTalmud.Catalog

namespace Talmud.ReservedPortions
open Catalog

/- SOURCE: Bava Kamma 78b:13–15.
MODELING: Track the sale condition alone with three possible retained interests. Assume fixed horn and removable fleece are outside the affected core. -/

def whole (affected : Prop) (fixedPart : Prop) (fleece : Prop) := ¬affected ∧ ¬fixedPart ∧ ¬fleece

def core (p : Person) (affected : Prop) := p=rabi ∧ ¬affected

def stable (affected : Prop) (fixedPart : Prop) := ¬affected ∧ ¬fixedPart

theorem intermediateScope (affected : Prop) (fixedPart : Prop) (fleece : Prop) : (whole affected fixedPart fleece → stable affected fixedPart) ∧ (stable affected fixedPart → core rabi affected) := by
  unfold whole core stable at *
  grind

theorem identifyingTheReservation (affected : Prop) (fixedPart : Prop) (fleece : Prop) : core rabi affected ∧ stable affected fixedPart ∧ ¬whole affected fixedPart fleece ↔ ¬affected ∧ ¬fixedPart ∧ fleece := by
  unfold whole core stable at *
  grind

end Talmud.ReservedPortions
