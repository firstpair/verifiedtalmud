import VerifiedTalmud.Catalog

namespace Talmud.BirdFitness
open Catalog
set_option autoImplicit false

def fitness (p : Person) (l f a b : Prop) := p=«rabbi-akiva» ∧ ((l → f) ∧ (a ↔ f) ∧ (b ↔ l))

theorem difference (l f a b : Prop) (x : fitness «rabbi-akiva» l f a b) : (b → a) ∧ (¬(a ↔ b) ↔ f ∧ ¬l) := by
  unfold fitness at *
  grind

theorem test (l f : Prop) : (fitness «rabbi-akiva» l f True False ∨ fitness «rabbi-akiva» l f False True) ↔ f ∧ ¬l := by
  unfold fitness at *
  grind

end Talmud.BirdFitness
