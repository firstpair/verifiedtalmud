import VerifiedTalmud.Catalog

namespace Talmud.DoubtOrigins
open Catalog
set_option autoImplicit false

def leniency (p : Person) (v h : Prop) := p=«rav-zera» ∧ (v ∧ ¬h)

theorem objects (h : Prop) : (leniency «rav-zera» True h ∧ ¬ leniency «rav-zera» False h) ↔ ¬h := by
  unfold leniency at *
  grind

theorem possession (h : Prop) : ¬ leniency «rav-zera» False h ∧ (leniency «rav-zera» True h ↔ ¬h) := by
  unfold leniency at *
  grind

end Talmud.DoubtOrigins
