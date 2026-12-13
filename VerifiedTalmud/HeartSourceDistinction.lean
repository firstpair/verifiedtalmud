import VerifiedTalmud.Catalog

namespace Talmud.HeartSourceDistinction
open Catalog

/- SOURCE: Keritot 22a:6–8.
MODELING: Reconcile the general list and Rav's ruling by the proposed source distinction. Liability tracks the stronger sanction under discussion, not bare prohibition. -/

def baraita (intrinsic : Prop) (liable : Prop) := intrinsic → ¬liable

def answer (p : Person) (external : Prop) (liable : Prop) := p=rav ∧ (external → liable)

theorem coexistenceBoundary (intrinsic : Prop) (external : Prop) (liable : Prop) : answer rav external liable → baraita intrinsic liable → ¬(intrinsic ∧ external) := by
  unfold baraita answer at *
  grind

theorem reconstructionWithCompleteness (intrinsic : Prop) (external : Prop) (liable : Prop) : answer rav external liable → baraita intrinsic liable → intrinsic ∨ external → (liable ↔ external ∧ ¬intrinsic) := by
  unfold baraita answer at *
  grind

end Talmud.HeartSourceDistinction
