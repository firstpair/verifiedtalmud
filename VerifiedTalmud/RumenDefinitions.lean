import VerifiedTalmud.Catalog

namespace Talmud.RumenDefinitions
open Catalog

/- SOURCE: Chullin 50b:4–7.
MODELING: Test the answer to Rav Ashi pointwise. Compare the bare region reported by Samuel with the broader exposed region, leaving the Western entire-rumen reading distinct. -/

def included (p : Person) (bare : Prop) (exposed : Prop) := p=«shmuel-(amora)» ∧ (bare → exposed)

def western (exposed : Prop) (whole : Prop) := whole ∧ ¬exposed

theorem localAgreement (bare : Prop) (exposed : Prop) (whole : Prop) : included «shmuel-(amora)» bare exposed → western exposed whole → ¬bare := by
  unfold included western at *
  grind

theorem strictInclusion  : included «shmuel-(amora)» False True ∧ ¬included «shmuel-(amora)» True False := by
  unfold included at *
  grind

end Talmud.RumenDefinitions
