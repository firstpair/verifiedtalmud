import VerifiedTalmud.Catalog

namespace Talmud.PriorityCounterexample
open Catalog

/- SOURCE: Yevamot 7a:1–3.
MODELING: The burial example challenges transitivity of precedence among obligations. Treat the proposed inference and counterexample as logical alternatives, excluding broader conclusions. -/

def priorityCounterexample (burialService : Prop) (serviceSabbath : Prop) (burialSabbath : Prop) := burialService ∧ serviceSabbath ∧ ¬burialSabbath

theorem criterion (burialService : Prop) (serviceSabbath : Prop) (burialSabbath : Prop) (h : priorityCounterexample burialService serviceSabbath burialSabbath) : ¬(burialService → serviceSabbath → burialSabbath) := by
  unfold priorityCounterexample at *
  grind

theorem consequence (burialSabbath : Prop) : ¬priorityCounterexample True True burialSabbath ↔ burialSabbath := by
  unfold priorityCounterexample at *
  grind

end Talmud.PriorityCounterexample
