import VerifiedTalmud.Catalog

namespace Talmud.RelativeCourt
open Catalog
set_option autoImplicit false

def eligible (p : Person) (a b : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (¬a ∧ ¬b)

theorem symmetry (a b : Prop) (x : eligible «rabbi-yishmael-b-elisha» a b) : eligible «rabbi-yishmael-b-elisha» b a ∧ ¬eligible «rabbi-yishmael-b-elisha» (¬a) b := by
  unfold eligible at *
  grind

theorem oneSide (a b : Prop) (h : ¬a) (k : ¬eligible «rabbi-yishmael-b-elisha» a b) : b ∧ ¬eligible «rabbi-yishmael-b-elisha» b a := by
  unfold eligible at *
  grind

end Talmud.RelativeCourt
