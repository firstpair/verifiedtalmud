import VerifiedTalmud.Catalog

namespace Talmud.MockeryAndEnd
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:8:11.
MODELING: Use the paired stages of the saying transmitted by Pinhas. Test whether the first stage alone licenses an inference to the last. -/

def saying (p : Person) (mockery : Prop) (affliction : Prop) (endLoss : Prop) := p=«rabbi-pinchas» ∧ (mockery → affliction ∧ endLoss)

def shortcut (affliction : Prop) (endLoss : Prop) := affliction → endLoss

theorem missingAntecedent (mockery : Prop) (affliction : Prop) (endLoss : Prop) : saying «rabbi-pinchas» mockery affliction endLoss → ¬shortcut affliction endLoss → ¬mockery ∧ affliction := by
  unfold saying shortcut at *
  grind

theorem identifyingTheScope (mockery : Prop) (affliction : Prop) (endLoss : Prop) : saying «rabbi-pinchas» mockery affliction endLoss → (affliction → mockery) → shortcut affliction endLoss := by
  unfold saying shortcut at *
  grind

end Talmud.MockeryAndEnd
