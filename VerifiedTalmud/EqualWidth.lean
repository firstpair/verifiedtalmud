import VerifiedTalmud.Catalog

namespace Talmud.EqualWidth
open Catalog
set_option autoImplicit false

def pair (p : Person) (q : Person) (d w : Nat) (a b : Prop) := p=«rabbah-b-nachmani» ∧ q=«rav-yosef-b-chiyya» ∧ (((a ↔ w≤d) ∧ (b ↔ w<d)) ∨ ((b ↔ w≤d) ∧ (a ↔ w<d)))

theorem border (d w : Nat) (a b : Prop) (x : pair «rabbah-b-nachmani» «rav-yosef-b-chiyya» d w a b) : (¬(a ↔ b) ↔ d=w) := by
  unfold pair at *
  grind

theorem infer (d w : Nat) (a b : Prop) (x : pair «rabbah-b-nachmani» «rav-yosef-b-chiyya» d w a b) : (a ∧ b ↔ w<d) ∧ (¬a ∧ ¬b ↔ d<w) := by
  unfold pair at *
  grind

end Talmud.EqualWidth
