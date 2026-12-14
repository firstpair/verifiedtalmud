import VerifiedTalmud.Catalog

namespace Talmud.ExaminationAndPresumption
open Catalog
set_option autoImplicit false

def answer (p : Person) (e r n : Prop) := p=«rava» ∧ ((r ↔ ¬e) ∧ (e → ¬n))

theorem negative (e r n : Prop) (x : answer «rava» e r n) (k : e) : ¬r ∧ ¬n := by
  unfold answer at *
  grind

theorem absence (e r n : Prop) (x : answer «rava» e r n) (h : ¬r) : e ∧ ¬n := by
  unfold answer at *
  grind

end Talmud.ExaminationAndPresumption
