import VerifiedTalmud.Catalog

namespace Talmud.OrphanPropertyTransfer
open Catalog

/- SOURCE: Gittin 52a:16–18.
MODELING: Distinguish Rav Nahman's recognition of the guardian from Shmuel's necessary condition for transfer. Payment is not assumed sufficient. -/

def steward (p : Person) (entrusted : Prop) (authorized : Prop) := p=«rav-nachman-b-yaakov» ∧ (entrusted → authorized)

def transfer (p : Person) (paid : Prop) (acquired : Prop) := p=«shmuel-(amora)» ∧ (acquired → paid)

theorem incompleteSale (entrusted : Prop) (authorized : Prop) (paid : Prop) (acquired : Prop) : steward «rav-nachman-b-yaakov» entrusted authorized → transfer «shmuel-(amora)» paid acquired → entrusted → ¬paid → authorized ∧ ¬acquired := by
  unfold steward transfer at *
  grind

theorem independentGaps (entrusted : Prop) (authorized : Prop) (paid : Prop) (acquired : Prop) : steward «rav-nachman-b-yaakov» entrusted authorized → transfer «shmuel-(amora)» paid acquired → acquired → ¬authorized → paid ∧ ¬entrusted := by
  unfold steward transfer at *
  grind

end Talmud.OrphanPropertyTransfer
