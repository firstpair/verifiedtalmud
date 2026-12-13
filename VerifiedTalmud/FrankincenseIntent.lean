import VerifiedTalmud.Catalog

namespace Talmud.FrankincenseIntent
open Catalog
set_option autoImplicit false

def timeFault (p : Person) (r k : Prop) := p=«rabbi-yose-b-chalafta» ∧ (r ∨ k)

theorem difference (r k : Prop) : ¬timeFault «rabbi-yose-b-chalafta» r k ↔ ¬r ∧ ¬k := by
  unfold timeFault at *
  grind

theorem joint (r k : Prop) (x : timeFault «rabbi-yose-b-chalafta» r k) : ¬(r ∧ k) ↔ ¬(r ↔ k) := by
  unfold timeFault at *
  grind

end Talmud.FrankincenseIntent
