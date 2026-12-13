import VerifiedTalmud.Catalog

namespace Talmud.PorridgeObjection
open Catalog

/- SOURCE: Beitzah 16a:13–14.
MODELING: Bread and porridge are both nonaccompaniments in the objection. The two truth values record proposed eligibility, not culinary facts. -/

def rulings (p : Person) (bread : Prop) (porridge : Prop) := p=abaye ∧ ¬bread ∧ porridge

theorem failedClassifier (bread : Prop) (porridge : Prop) (rule : Prop) : rulings abaye bread porridge → ¬(rule ↔ bread) ∨ ¬(rule ↔ porridge) := by
  unfold rulings at *
  grind

theorem requiredDistinction (bread : Prop) (porridge : Prop) (rule : Prop) : rulings abaye bread porridge → ((¬rule ↔ porridge) ↔ (rule ↔ bread)) := by
  unfold rulings at *
  grind

end Talmud.PorridgeObjection
