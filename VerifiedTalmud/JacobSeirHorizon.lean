import VerifiedTalmud.Catalog

namespace Talmud.JacobSeirHorizon
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:8.
MODELING: Model Jacob's announced destination as fulfilled now or in the future. His actual stop is different. Treat the lack of a recorded visit as no present fulfillment in the narrative only. -/

def journey (p : Person) (atSuccoth : Prop) (presentSeir : Prop) := p=«jacob» ∧ atSuccoth ∧ ¬presentSeir

def fulfilled (presentSeir : Prop) (futureSeir : Prop) := presentSeir ∨ futureSeir

theorem futureReading (atSuccoth : Prop) (presentSeir : Prop) (futureSeir : Prop) : journey «jacob» atSuccoth presentSeir → (fulfilled presentSeir futureSeir ↔ futureSeir) := by
  unfold journey fulfilled at *
  grind

theorem limitsOfPresentEvidence (atSuccoth : Prop) (presentSeir : Prop) : journey «jacob» atSuccoth presentSeir → fulfilled presentSeir True ∧ ¬fulfilled presentSeir False := by
  unfold journey fulfilled at *
  grind

end Talmud.JacobSeirHorizon
