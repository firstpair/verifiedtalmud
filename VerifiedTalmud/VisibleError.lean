import VerifiedTalmud.Catalog

namespace Talmud.VisibleError
open Catalog

/- SOURCE: Menachot 49a:14–15.
MODELING: Rava distinguishes a wrong designation whose error the procedure reveals from one the procedure does not expose. Isolate this disqualification only. -/

def visibleError (p : Person) (wrong : Prop) (visible : Prop) := p=rava ∧ (wrong ∧ ¬visible)

theorem criterion (wrong : Prop) : visibleError rava wrong False ∧ ¬visibleError rava wrong True ↔ wrong := by
  unfold visibleError at *
  grind

theorem consequence (wrong : Prop) (visible : Prop) (second : Prop) : visibleError rava wrong (visible ∨ second) ↔ visibleError rava wrong visible ∧ visibleError rava wrong second := by
  unfold visibleError at *
  grind

end Talmud.VisibleError
