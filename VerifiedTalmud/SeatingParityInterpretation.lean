import VerifiedTalmud.Catalog

namespace Talmud.SeatingParityInterpretation
open Catalog

/- SOURCE: Bava Metzia 84b:14–16.
MODELING: Read the second objection as demanding parity in the two students’ seating after the father’s request. This imposes no claim of equal learning. -/

def parity (a b : Person) (x y : Prop) := a=rabi ∧ b=«rabbi-elazar-b-shimon» ∧ (x ↔ y)

def paternal (firstSeat : Prop) (request : Prop) := request → ¬firstSeat

theorem linkedOutcomes (firstSeat : Prop) (secondSeat : Prop) (request : Prop) : parity rabi «rabbi-elazar-b-shimon» firstSeat secondSeat → paternal firstSeat request → request → ¬firstSeat ∧ ¬secondSeat := by
  unfold parity paternal at *
  grind

theorem choiceLeftOpen  : parity rabi «rabbi-elazar-b-shimon» True True ∧ paternal True False ∧ parity rabi «rabbi-elazar-b-shimon» False False ∧ paternal False False := by
  unfold parity paternal at *
  grind

end Talmud.SeatingParityInterpretation
