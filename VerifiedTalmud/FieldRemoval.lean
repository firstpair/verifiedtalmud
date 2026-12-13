import VerifiedTalmud.Catalog

namespace Talmud.FieldRemoval
open Catalog
set_option autoImplicit false

def needed (p : Person) (a f n : Prop) := p=«rav-zera» ∧ ((a → f) ∧ (f → ¬n))

theorem inference (a f n : Prop) (x : needed «rav-zera» a f n) (q : n) : ¬a ∧ ¬f := by
  unfold needed at *
  grind

theorem limit (a n : Prop) : (needed «rav-zera» a True n ∨ needed «rav-zera» a False n) ↔ ¬(a ∧ n) := by
  unfold needed at *
  grind

end Talmud.FieldRemoval
