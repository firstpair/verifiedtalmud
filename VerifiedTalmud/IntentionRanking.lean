import VerifiedTalmud.Catalog

namespace Talmud.IntentionRanking
open Catalog

/- SOURCE: Horayot 10b:15–16.
MODELING: Encode comparative rank alone in arbitrary ordered units. Contrast the initial formulation attributed to Rav Nahman bar Yitzhak with its emendation after Rav’s teaching. -/

def initial (p : Person) (transgression : Nat) (commandment : Nat) := p=«rav-nahman-b-yitzhak» ∧ commandment<transgression

def amended (transgression : Nat) (commandment : Nat) := transgression=commandment

theorem stableInference (transgression : Nat) (commandment : Nat) : initial «rav-nahman-b-yitzhak» transgression commandment ∨ amended transgression commandment ↔ commandment≤transgression := by
  unfold initial amended at *
  grind

theorem positiveRank (transgression : Nat) (commandment : Nat) : 0<commandment → (initial «rav-nahman-b-yitzhak» transgression commandment ∨ amended transgression commandment) → 0<transgression := by
  unfold initial amended at *
  grind

end Talmud.IntentionRanking
