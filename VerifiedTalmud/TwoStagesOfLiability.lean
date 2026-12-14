import VerifiedTalmud.Catalog

namespace Talmud.TwoStagesOfLiability
open Catalog

/- SOURCE: Shevuot 18a:4–6.
MODELING: Compare Rava's suggested identification of the liability stage with the alternative of Adda bar Matna. Entry contrasts with withdrawal as the ground. -/

def first (p : Person) (near : Prop) (liable : Prop) (entry : Prop) := p=rava ∧ near ∧ liable ∧ entry

def other (p : Person) (near : Prop) (liable : Prop) (entry : Prop) := p=«rav-adda-b-matna» ∧ ¬near ∧ liable ∧ ¬entry

theorem timingDecides (near : Prop) (liable : Prop) (entry : Prop) : first rava near liable entry ∨ other «rav-adda-b-matna» near liable entry → (near ↔ entry) := by
  unfold first other at *
  grind

theorem outcomeAloneInsufficient (liable : Prop) : liable → first rava True liable True ∧ other «rav-adda-b-matna» False liable False := by
  unfold first other at *
  grind

end Talmud.TwoStagesOfLiability
