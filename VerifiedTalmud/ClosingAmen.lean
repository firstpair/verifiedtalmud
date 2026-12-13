import VerifiedTalmud.Catalog

namespace Talmud.ClosingAmen
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 7:4:5.
MODELING: Model Johanan’s generalization from a singled-out instance under the subject objection. The closing Amen allows distinct subjects to count as one in Tanhuma’s reply. -/

def narrow (p : Person) (linked : Prop) (single : Prop) := p=«rabbi-yochanan-b-napacha» ∧ linked ∧ single

def expanded (linked : Prop) (single : Prop) (amen : Prop) := linked ∧ (single ∨ amen)

theorem extension (linked : Prop) (single : Prop) (amen : Prop) : expanded linked single amen ∧ ¬narrow «rabbi-yochanan-b-napacha» linked single ↔ linked ∧ ¬single ∧ amen := by
  unfold narrow expanded at *
  grind

theorem failureDespiteClosure (linked : Prop) (single : Prop) (amen : Prop) : amen → (¬expanded linked single amen ↔ ¬linked) := by
  unfold expanded at *
  grind

end Talmud.ClosingAmen
