import VerifiedTalmud.Catalog

namespace Talmud.StackedBrickDays
open Catalog
set_option autoImplicit false

def source (p : Person) (f b d : Prop) := p=«rav-zera» ∧ (d ↔ f ∧ b)

theorem permit (f b d : Prop) (x : source «rav-zera» f b d) (h : d) : f ∧ b ∧ ¬(source «rav-zera» False b d) := by
  unfold source at *
  grind

theorem switch (b a q : Prop) (x : source «rav-zera» True b a) (y : source «rav-zera» False b q) : (¬(a ↔ q) ↔ b) ∧ ¬q := by
  unfold source at *
  grind

end Talmud.StackedBrickDays
