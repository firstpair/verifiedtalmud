import VerifiedTalmud.Catalog

namespace Talmud.SymmetricOaths
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:6:1–3.
MODELING: Use Yose ben Abun’s warning on permitted matters as the baseline. The opponent’s proposed parity requires both oath directions to carry liability. The name records the source for the baseline, not authorship of the parity objection. Do not assign a generation to ben Bathyra. -/

def analogy (p : Person) (permitted : Prop) (positive : Prop) (negative : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (permitted ∧ positive ∧ negative)

theorem criterion (permitted : Prop) (positive : Prop) (negative : Prop) (h : permitted) : ¬analogy «rebbi-yose-b-rebbu-abun» permitted positive negative ↔ ¬positive ∨ ¬negative := by
  unfold analogy at *
  grind

theorem consequence (permitted : Prop) (positive : Prop) (negative : Prop) : analogy «rebbi-yose-b-rebbu-abun» permitted True negative ∧ ¬analogy «rebbi-yose-b-rebbu-abun» permitted positive negative ↔ permitted ∧ negative ∧ ¬positive := by
  unfold analogy at *
  grind

end Talmud.SymmetricOaths
