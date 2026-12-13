import VerifiedTalmud.Catalog

namespace Talmud.AnalogousFitness
open Catalog
set_option autoImplicit false

def fitness (p : Person) (l c a b : Prop) := p=«rava» ∧ ((a ↔ l) ∧ (b ↔ l ∨ c))

theorem extension (l c a b : Prop) (x : fitness «rava» l c a b) : (b ∧ ¬a ↔ c ∧ ¬l) ∧ (a → b) := by
  unfold fitness at *
  grind

theorem sensitivity (l c a b : Prop) (x : fitness «rava» l c a b) : (fitness «rava» l (¬c) a b ↔ l) := by
  unfold fitness at *
  grind

end Talmud.AnalogousFitness
