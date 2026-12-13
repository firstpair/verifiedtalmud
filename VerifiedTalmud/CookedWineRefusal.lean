import VerifiedTalmud.Catalog

namespace Talmud.CookedWineRefusal
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:3.
MODELING: Compare Immi's reported refusal and counterfactual with the guests' expressed willingness, without making a practical ruling. -/

def host (p : Person) (uncovered : Prop) (served : Prop) := p=«rabbi-ammi» ∧ (served ↔ ¬uncovered)

def request (served : Prop) (willing : Prop) := willing → served

theorem requestAndRefusal (uncovered : Prop) (served : Prop) (willing : Prop) : host «rabbi-ammi» uncovered served → willing → (request served willing ↔ ¬uncovered) := by
  unfold host request at *
  grind

theorem causeOfTheMismatch (uncovered : Prop) (served : Prop) (willing : Prop) : host «rabbi-ammi» uncovered served → (¬request served willing ↔ willing ∧ uncovered) := by
  unfold host request at *
  grind

end Talmud.CookedWineRefusal
