import VerifiedTalmud.Catalog

namespace Talmud.GiftEvidence
open Catalog

/- SOURCE: Kiddushin 50b:4–6.
MODELING: Test Rabba’s proposed inference from gifts as evidence of betrothal. A mistaken initial ceremony supplies the alternative explanation. Abaye disputes the inference to general cases. -/

def evidence (p : Person) (gift : Prop) (mistaken : Prop) := p=«rabbah-b-nachmani» ∧ (gift ∧ ¬mistaken)

theorem criterion (gift : Prop) (mistaken : Prop) : gift ∧ ¬evidence «rabbah-b-nachmani» gift mistaken ↔ gift ∧ mistaken := by
  unfold evidence at *
  grind

theorem consequence (gift : Prop) (mistaken : Prop) (other : Prop) (h : ¬(evidence «rabbah-b-nachmani» gift mistaken ↔ evidence «rabbah-b-nachmani» gift other)) : gift ∧ ¬(mistaken ↔ other) := by
  unfold evidence at *
  grind

end Talmud.GiftEvidence
