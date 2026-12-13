import VerifiedTalmud.Catalog

namespace Talmud.ValidityCredit
open Catalog

/- SOURCE: Menachot 28a:2–5.
MODELING: Rava separates fitness from credit toward the owner’s obligation. In the cited case model correct intent as required for credit, with ordinary fitness otherwise held independent. -/

def credited (p : Person) (valid : Prop) (intended : Prop) := p=rava ∧ (valid ∧ intended)

theorem criterion (valid : Prop) (intended : Prop) : valid ∧ ¬credited rava valid intended ↔ valid ∧ ¬intended := by
  unfold credited at *
  grind

theorem consequence (valid : Prop) (intended : Prop) (h : ¬(valid ↔ credited rava valid intended)) : valid ∧ ¬credited rava valid intended := by
  unfold credited at *
  grind

end Talmud.ValidityCredit
