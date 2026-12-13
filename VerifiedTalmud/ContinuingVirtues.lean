import VerifiedTalmud.Catalog

namespace Talmud.ContinuingVirtues
open Catalog

/- SOURCE: Sotah 49b:19.
MODELING: Treat the two self-reports as proposed counterexamples to universal cessation. Neither individual claim measures the prevalence of the corresponding virtue. -/

def humilityWitness (p : Person) (humble : Prop) := p=«rav-yosef-b-chiyya» ∧ humble

def fearWitness (p : Person) (fearful : Prop) := p=«rav-nachman-b-yaakov» ∧ fearful

theorem jointRebuttal (humble : Prop) (fearful : Prop) : humilityWitness «rav-yosef-b-chiyya» humble → fearWitness «rav-nachman-b-yaakov» fearful → ¬(¬humble ∨ ¬fearful) := by
  unfold humilityWitness fearWitness at *
  grind

theorem separateScope  : humilityWitness «rav-yosef-b-chiyya» True ∧ ¬fearWitness «rav-nachman-b-yaakov» False := by
  unfold humilityWitness fearWitness at *
  grind

end Talmud.ContinuingVirtues
