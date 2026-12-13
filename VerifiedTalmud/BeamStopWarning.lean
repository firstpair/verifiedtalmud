import VerifiedTalmud.Catalog

namespace Talmud.BeamStopWarning
open Catalog

/- SOURCE: Bava Kamma 31a:8–11.
MODELING: Assume two mutually exclusive kinds of stop. Compare the initial warning-based reading with the proposed limitation to stopping for rest. These are competing explanations. -/

def first (rest : Prop) (adjust : Prop) (warn : Prop) (liable : Prop) := liable ↔ (rest ∨ adjust) ∧ ¬warn

def second (rest : Prop) (warn : Prop) (liable : Prop) := liable ↔ rest ∧ ¬warn

theorem decisiveCase (rest : Prop) (adjust : Prop) (warn : Prop) (liable : Prop) : first rest adjust warn liable → (¬second rest warn liable ↔ adjust ∧ ¬rest ∧ ¬warn) := by
  unfold first second at *
  grind

theorem warningMasksDisagreement (rest : Prop) (adjust : Prop) (warn : Prop) : rest ∨ adjust → (first rest adjust warn False ∧ second rest warn False ↔ warn) := by
  unfold first second at *
  grind

end Talmud.BeamStopWarning
