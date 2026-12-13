import VerifiedTalmud.Catalog

namespace Talmud.MinorBinding
open Catalog
set_option autoImplicit false

def reading (i l c : Prop) := (i ∧ ¬c ∧ (l → i))

theorem penalty (i c : Prop) : (reading i True c ∧ reading i False c) ↔ i ∧ ¬c := by
  unfold reading at *
  grind

theorem dilemma (i l c : Prop) (x : reading i l c) (a : ¬l) : ¬(i → l) ∧ ¬c := by
  unfold reading at *
  grind

end Talmud.MinorBinding
