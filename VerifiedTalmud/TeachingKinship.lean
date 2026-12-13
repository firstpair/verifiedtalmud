import VerifiedTalmud.Catalog

namespace Talmud.TeachingKinship
open Catalog
set_option autoImplicit false

def ascribed (p : Person) (b s t : Prop) := p=«rabbi-elazar-b-pedat» ∧ (b ∨ s) ∨ p=«rabbi-yonatan» ∧ (b ∨ t)

theorem common (b s t : Prop) (x : ¬b) : (ascribed «rabbi-elazar-b-pedat» b s t ∧ ascribed «rabbi-yonatan» b s t) ↔ s ∧ t := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yonatan» := by decide
  unfold ascribed at *
  grind

theorem separate (b s t : Prop) : (ascribed «rabbi-elazar-b-pedat» b s t ∧ ¬ascribed «rabbi-yonatan» b s t) ↔ ¬b ∧ s ∧ ¬t := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yonatan» := by decide
  unfold ascribed at *
  grind

end Talmud.TeachingKinship
