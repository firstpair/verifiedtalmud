import VerifiedTalmud.Catalog

namespace Talmud.WipingBread
open Catalog
set_option autoImplicit false

def restricted (p : Person) (w c s : Prop) := p=«rav-zera» ∧ (w ∧ c ∧ s)

theorem defects (w c s : Prop) : ¬restricted «rav-zera» w c s ↔ (¬w ∨ ¬c ∨ ¬s) := by
  unfold restricted at *
  grind

theorem comparison (c s : Prop) (x : ¬restricted «rav-zera» True c s) : ¬restricted «rav-zera» False c s ∧ (¬c ∨ ¬s) := by
  unfold restricted at *
  grind

end Talmud.WipingBread
