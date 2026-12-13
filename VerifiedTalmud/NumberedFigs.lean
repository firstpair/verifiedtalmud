import VerifiedTalmud.Catalog

namespace Talmud.NumberedFigs
open Catalog
set_option autoImplicit false

def figs (p : Person) (j f l : Prop) := p=«rav-zera» ∧ ((j → l) ∧ (f → ¬l))

theorem challenge (j f l : Prop) (x : figs «rav-zera» j f l) : ¬(j ∧ f) ∧ (j ∨ f → (j ↔ l)) := by
  unfold figs at *
  grind

theorem comparison (a b : Prop) : (figs «rav-zera» a False True ∧ figs «rav-zera» b True False) ↔ ¬b := by
  unfold figs at *
  grind

end Talmud.NumberedFigs
