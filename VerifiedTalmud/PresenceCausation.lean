import VerifiedTalmud.Catalog

namespace Talmud.PresenceCausation
open Catalog
set_option autoImplicit false

def loss (p : Person) (a v : Prop) := p=«rabbah-b-nachmani» ∧ (v ↔ ¬a)

theorem contrast (a v : Prop) (h : loss «rabbah-b-nachmani» a v) : loss «rabbah-b-nachmani» (¬a) (¬v) ∧ ¬loss «rabbah-b-nachmani» a (¬v) := by
  unfold loss at *
  grind

theorem infer (a b v w : Prop) (h : loss «rabbah-b-nachmani» a v) (k : loss «rabbah-b-nachmani» b w) : (v ↔ w) ↔ (a ↔ b) := by
  unfold loss at *
  grind

end Talmud.PresenceCausation
