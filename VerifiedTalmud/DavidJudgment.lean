import VerifiedTalmud.Catalog

namespace Talmud.DavidJudgment
open Catalog
set_option autoImplicit false

def requests (p : Person) (f w : Prop) := p=«king-david» ∧ (f ∧ ¬w)

theorem contrast (f w : Prop) (h : requests «king-david» f w) : ¬(f → w) ∧ ¬(¬w → ¬f) := by
  unfold requests at *
  grind

theorem further (f w : Prop) (h : requests «king-david» f w) (g : Prop) (k : g → w) : ¬g ∧ ¬(f → g) := by
  unfold requests at *
  grind

end Talmud.DavidJudgment
