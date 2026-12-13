import VerifiedTalmud.Catalog

namespace Talmud.MissingReceiptObjection
open Catalog

/- SOURCE: Arakhin 22b:8.
MODELING: Test Rava's proposed explanation as a general obstacle against the objection from collection in absence. The cited oath condition is necessary and not by itself an affirmative award. -/

def bar (p : Person) (receiptRisk : Prop) (collection : Prop) := p=rava ∧ (receiptRisk → ¬collection)

def condition (oath : Prop) (collection : Prop) := collection → oath

theorem oathDoesNotDisproveObstacle (receiptRisk : Prop) (oath : Prop) : receiptRisk → oath → bar rava receiptRisk False ∧ condition oath False := by
  unfold bar condition at *
  grind

theorem counterexampleNeedsActualCollection (receiptRisk : Prop) (oath : Prop) (collection : Prop) : condition oath collection → ¬bar rava receiptRisk collection → receiptRisk ∧ oath ∧ collection := by
  unfold bar condition at *
  grind

end Talmud.MissingReceiptObjection
