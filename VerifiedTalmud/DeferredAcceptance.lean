import VerifiedTalmud.Catalog

namespace Talmud.DeferredAcceptance
open Catalog

/- SOURCE: Sanhedrin 61a:12–13.
MODELING: Model Rabba’s juxtaposed speech and action grounds and the answer distinguishing acceptance explicitly deferred until action. -/

def speech (p : Person) (spoken : Prop) (liable : Prop) := p=«rabbah-b-nachmani» ∧ (spoken → liable)

def conditionalRule (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) := liable ↔ acted ∨ (spoken ∧ ¬deferred)

theorem exception (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) : conditionalRule spoken acted deferred liable → (¬speech «rabbah-b-nachmani» spoken liable ↔ spoken ∧ deferred ∧ ¬acted) := by
  unfold speech conditionalRule at *
  grind

theorem jointEffect (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) : conditionalRule spoken acted deferred liable → ¬deferred → speech «rabbah-b-nachmani» spoken liable ∧ (acted → liable) := by
  unfold speech conditionalRule at *
  grind

end Talmud.DeferredAcceptance
