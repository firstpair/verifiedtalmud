import VerifiedTalmud.Catalog

namespace Talmud.OfferingRemainder
open Catalog
set_option autoImplicit false

def destination (p : Person) (v g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬g ∧ v ∨ p=«rabbi-elazar-b-pedat» ∧ g ∧ v ∨ p=«shmuel-(amora)» ∧ ¬v ∧ g

theorem opposed (v g h : Prop) (x : destination «rabbi-yochanan-b-napacha» v g) (y : destination «rabbi-elazar-b-pedat» v h) : (g ↔ ¬h) ∧ ¬(g ↔ h) := by
  have a : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  have b : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have c : «rabbi-elazar-b-pedat» ≠ «shmuel-(amora)» := by decide
  unfold destination at *
  grind

theorem separate (v : Prop) : (destination «rabbi-elazar-b-pedat» v True ↔ v) ∧ (destination «shmuel-(amora)» v True ↔ ¬v) := by
  have a : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  have b : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have c : «rabbi-elazar-b-pedat» ≠ «shmuel-(amora)» := by decide
  unfold destination at *
  grind

end Talmud.OfferingRemainder
