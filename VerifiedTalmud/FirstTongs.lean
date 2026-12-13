import VerifiedTalmud.Catalog

namespace Talmud.FirstTongs
open Catalog

/- SOURCE: Pesachim 54a:7.
MODELING: Model Yehuda's regress premise and the proposed mold as a counterexample to necessity. The possible alternative does not establish actual manufacture. -/

def strict (p : Person) (priorPair : Prop) (humanMade : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (humanMade → priorPair)

def reply (priorPair : Prop) (humanMade : Prop) (mold : Prop) := humanMade → priorPair ∨ mold

theorem sourceOfDisagreement (priorPair : Prop) (humanMade : Prop) (mold : Prop) : reply priorPair humanMade mold ∧ ¬strict «rabbi-yehudah-b-ilai» priorPair humanMade ↔ humanMade ∧ ¬priorPair ∧ mold := by
  unfold strict reply at *
  grind

theorem whatPossibilityShows (mold : Prop) : reply False True mold ∧ reply False False mold ↔ mold := by
  unfold reply at *
  grind

end Talmud.FirstTongs
