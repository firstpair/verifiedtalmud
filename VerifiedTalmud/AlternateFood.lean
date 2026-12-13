import VerifiedTalmud.Catalog

namespace Talmud.AlternateFood
open Catalog
set_option autoImplicit false

def precaution (p : Person) (a f : Prop) := p=«rabbah-b-nachmani» ∧ (a ∧ f)

theorem comparison (a f g : Prop) : (¬ precaution «rabbah-b-nachmani» False f ∧ precaution «rabbah-b-nachmani» a f ∧ ¬ precaution «rabbah-b-nachmani» a g) ↔ a ∧ f ∧ ¬g := by
  unfold precaution at *
  grind

theorem noUniform (a : Prop) (f : Prop → Prop) : ¬(precaution «rabbah-b-nachmani» a (f a) ∧ ¬ precaution «rabbah-b-nachmani» True (f True)) := by
  unfold precaution at *
  grind

end Talmud.AlternateFood
