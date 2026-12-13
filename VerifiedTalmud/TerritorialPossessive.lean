import VerifiedTalmud.Catalog

namespace Talmud.TerritorialPossessive
open Catalog

/- SOURCE: Chullin 136a:7–8.
MODELING: For first fruits compare a singular ownership restriction with the location reading after the inclusive language. Assume every other requirement holds. -/

def exclusive (joint : Prop) (domestic : Prop) (liable : Prop) := liable ↔ domestic ∧ ¬joint

def territorial (domestic : Prop) (liable : Prop) := liable ↔ domestic

theorem addedCases (joint : Prop) (domestic : Prop) (liable : Prop) : territorial domestic liable → (¬exclusive joint domestic liable ↔ domestic ∧ joint) := by
  unfold exclusive territorial at *
  grind

theorem foreignOwnershipImmaterial (joint : Prop) (domestic : Prop) (liable : Prop) : (¬domestic → exclusive joint domestic False ∧ territorial domestic False) ∧ (¬joint → (exclusive joint domestic liable ↔ territorial domestic liable)) := by
  unfold exclusive territorial at *
  grind

end Talmud.TerritorialPossessive
