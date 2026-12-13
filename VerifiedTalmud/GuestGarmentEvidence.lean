import VerifiedTalmud.Catalog

namespace Talmud.GuestGarmentEvidence
open Catalog

/- SOURCE: Bava Metzia 30a:4–5.
MODELING: Compare allowing spreading for the garment's benefit even with private gain against requiring an unmixed purpose. Guest exposure blocks both tests for the independent reason in the reply. -/

def combined (care : Prop) (guests : Prop) := care ∧ ¬guests

def exclusive (care : Prop) (benefit : Prop) (guests : Prop) := care ∧ ¬benefit ∧ ¬guests

theorem unusableEvidence (care : Prop) (benefit : Prop) (guests : Prop) : combined care guests ∧ ¬exclusive care benefit guests ↔ care ∧ benefit ∧ ¬guests := by
  unfold combined exclusive at *
  grind

theorem removingRisk (care : Prop) (benefit : Prop) (guests : Prop) : (¬combined care guests ∧ ¬exclusive care benefit guests ∧ combined care False ∧ exclusive care benefit False) ↔ guests ∧ care ∧ ¬benefit := by
  unfold combined exclusive at *
  grind

end Talmud.GuestGarmentEvidence
