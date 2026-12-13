import VerifiedTalmud.Catalog

namespace Talmud.OathBreadth
open Catalog
set_option autoImplicit false

def oath (p : Person) (g i f : Prop) := p=«rav-zera» ∧ ((g → i) ∧ (f → ¬g))

theorem resolve (g i f : Prop) (x : oath «rav-zera» g i f) (q : g) : i ∧ ¬f := by
  unfold oath at *
  grind

theorem converse (i f : Prop) : (oath «rav-zera» True i f ∧ oath «rav-zera» False i f) ↔ i ∧ ¬f := by
  unfold oath at *
  grind

end Talmud.OathBreadth
