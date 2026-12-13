import VerifiedTalmud.Catalog

namespace Talmud.FestivalCounterexample
open Catalog
set_option autoImplicit false

def transfer (p : Person) (b e d : Prop) := p=«rav-pappa» ∧ ((b → e) ∧ (d → b))

theorem reject (b e d : Prop) (x : transfer «rav-pappa» b e d) (h : ¬e) : ¬d ∧ ¬b := by
  unfold transfer at *
  grind

theorem wages (b e d w : Prop) (a : d) (k : d → b) (h : ¬e) : ¬transfer «rav-pappa» b e d ∧ ¬((w ∨ b) → e) := by
  unfold transfer at *
  grind

end Talmud.FestivalCounterexample
