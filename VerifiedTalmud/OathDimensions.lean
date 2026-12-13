import VerifiedTalmud.Catalog

namespace Talmud.OathDimensions
open Catalog
set_option autoImplicit false

def expansion (p : Person) (f h n t : Prop) := (p=«rabbi-akiva» ∧ (n → t) ∨ p=«rabbi-yishmael-b-elisha» ∧ ¬t) ∧ (f ∨ t) ∧ (h ∨ n)

theorem challenge (f h n t : Prop) (x : expansion «rabbi-akiva» f h n t) (q : ¬h) : t ∧ expansion «rabbi-akiva» (¬f) h n t ∧ ¬expansion «rabbi-yishmael-b-elisha» f h n t := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold expansion at *
  grind

theorem common (f h n t : Prop) : (expansion «rabbi-akiva» f h n t ∧ expansion «rabbi-yishmael-b-elisha» f h n t) ↔ f ∧ h ∧ ¬n ∧ ¬t := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold expansion at *
  grind

end Talmud.OathDimensions
