import VerifiedTalmud.Catalog

namespace Talmud.BathhouseSpeech
open Catalog
set_option autoImplicit false

def permitted (p : Person) (i s : Prop) := p=«abaye» ∧ ¬(i ∧ s)

theorem language (i : Prop) : ¬(permitted «abaye» i True ↔ permitted «abaye» i False) ↔ i := by
  unfold permitted at *
  grind

theorem time (i s : Prop) (h : permitted «abaye» i s) (a : s) : ¬i ∧ ¬permitted «abaye» (¬i) s := by
  unfold permitted at *
  grind

end Talmud.BathhouseSpeech
