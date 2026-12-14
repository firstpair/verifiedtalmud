import VerifiedTalmud.Catalog

namespace Talmud.TemplePlaceAnalogy
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b c : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((a → c) ∧ (b → a))

theorem bound (a b c : Prop) (x : transfer «rabbi-yishmael-b-elisha» a b c) (h : ¬c) : ¬b ∧ ¬a := by
  unfold transfer at *
  grind

theorem limit (a b : Prop) : transfer «rabbi-yishmael-b-elisha» a b True ↔ (b → a) := by
  unfold transfer at *
  grind

end Talmud.TemplePlaceAnalogy
