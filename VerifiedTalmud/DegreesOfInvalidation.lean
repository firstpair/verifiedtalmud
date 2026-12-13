import VerifiedTalmud.Catalog

namespace Talmud.DegreesOfInvalidation
open Catalog

/- SOURCE: Meilah 8b:2.
MODELING: Track invalidity and the additional capacity to transmit impurity for the stated contact. Compare Rabbi Meir to the sages on sacred food versus heave. -/

def meir (p : Person) (sacred : Prop) (invalid : Prop) (transmits : Prop) := p=«rabbi-meir» ∧ invalid ∧ (transmits ↔ sacred)

def sages (invalid : Prop) (transmits : Prop) := invalid ∧ ¬transmits

theorem commonResult (sacred : Prop) (invalid : Prop) (transmits : Prop) : (meir «rabbi-meir» sacred invalid transmits ∨ sages invalid transmits) → invalid ∧ (meir «rabbi-meir» sacred invalid transmits ∧ sages invalid transmits ↔ ¬sacred) := by
  unfold meir sages at *
  grind

theorem distinctiveEvidence (sacred : Prop) (invalid : Prop) (transmits : Prop) : (meir «rabbi-meir» sacred invalid transmits ∨ sages invalid transmits) → transmits → sacred ∧ meir «rabbi-meir» sacred invalid transmits ∧ ¬sages invalid transmits := by
  unfold meir sages at *
  grind

end Talmud.DegreesOfInvalidation
