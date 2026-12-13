import VerifiedTalmud.Catalog

namespace Talmud.ReversedAct
open Catalog

/- SOURCE: Sanhedrin 64a:15–16.
MODELING: Menashe’s initial intent distinction and the study hall’s treatment of removal as another qualifying act. Track liability as a single proposition, not a count. -/

def intentRule (p : Person) (added : Prop) (honors : Prop) (liable : Prop) := p=«rav-menashe» ∧ (added → ¬honors → ¬liable)

def response (added : Prop) (removed : Prop) (liable : Prop) := added ∨ removed → liable

theorem intentConflict (added : Prop) (removed : Prop) (honors : Prop) (liable : Prop) : intentRule «rav-menashe» added honors liable → response added removed liable → added → honors := by
  unfold intentRule response at *
  grind

theorem removalFails (added : Prop) (removed : Prop) (honors : Prop) (liable : Prop) : response added removed liable → removed → ¬added → liable ∧ intentRule «rav-menashe» added honors liable := by
  unfold intentRule response at *
  grind

end Talmud.ReversedAct
