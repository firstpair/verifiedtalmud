import VerifiedTalmud.Catalog

namespace Talmud.SaleBeforeBlemish
open Catalog

/- SOURCE: Temurah 19b:5–6.
MODELING: Compare the waiting condition on sale with Shimon's permission without a blemish. Keep the allocation of proceeds under the first view separate. -/

def waiting (blemish : Prop) (sold : Prop) := sold → blemish

def early (p : Person) (blemish : Prop) (sold : Prop) := p=«shimon-bar-yochai» ∧ sold ∧ ¬blemish

def gift (sold : Prop) (fulfilled : Prop) := sold ∧ fulfilled

theorem timingSeparation (blemish : Prop) (sold : Prop) : ¬waiting blemish sold ↔ early «shimon-bar-yochai» blemish sold := by
  unfold waiting early at *
  grind

theorem proceedsDoNotSettleTiming (blemish : Prop) (sold : Prop) (fulfilled : Prop) : waiting blemish sold → gift sold fulfilled → blemish ∧ fulfilled ∧ ¬early «shimon-bar-yochai» blemish sold := by
  unfold waiting early gift at *
  grind

end Talmud.SaleBeforeBlemish
