import VerifiedTalmud.Catalog

namespace Talmud.FestivalDispute
open Catalog
set_option autoImplicit false

def reading (p : Person) (r d s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → d) ∧ s)

theorem objection (r d s : Prop) (x : reading «rabbi-yochanan-b-napacha» r d s) (h : ¬d) : ¬r ∧ ¬(s → d) := by
  unfold reading at *
  grind

theorem independence (s : Prop) : (reading «rabbi-yochanan-b-napacha» False True s ∧ reading «rabbi-yochanan-b-napacha» False False s) ↔ s := by
  unfold reading at *
  grind

end Talmud.FestivalDispute
