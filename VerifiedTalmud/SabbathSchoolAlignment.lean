import VerifiedTalmud.Catalog

namespace Talmud.SabbathSchoolAlignment
open Catalog
set_option autoImplicit false

def alignment (p : Person) (h s : Prop) := p=«rav-nachman-b-yaakov» ∧ (h ∧ ¬s)

theorem reversal (h s a b : Prop) (x : alignment «rav-nachman-b-yaakov» h s) (k : (a ↔ ¬h) ∧ (b ↔ ¬s)) : (s ↔ a) ∧ (h ↔ b) ∧ ¬(h ↔ s) := by
  unfold alignment at *
  grind

theorem unique (h s : Prop) (k : ¬(h ↔ s)) : alignment «rav-nachman-b-yaakov» h s ↔ (h ∧ ¬(alignment «rav-nachman-b-yaakov» s h)) := by
  unfold alignment at *
  grind

end Talmud.SabbathSchoolAlignment
