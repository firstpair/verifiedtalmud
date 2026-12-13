import VerifiedTalmud.Catalog

namespace Talmud.NearbyUncertainty
open Catalog

/- SOURCE: Shabbat 151a:6–7.
MODELING: Rav requires established proximity while Samuel’s proposed reading allows uncertainty. Assume mutually exclusive findings. -/

def strictRule (p : Person) (knownNear : Prop) := p=rav ∧ knownNear

def permissive (p : Person) (knownFar : Prop) := p=«shmuel-(amora)» ∧ ¬knownFar

theorem uncertaintyCase (knownNear : Prop) (knownFar : Prop) : permissive «shmuel-(amora)» knownFar ∧ ¬strictRule rav knownNear ↔ ¬knownNear ∧ ¬knownFar := by
  unfold strictRule permissive at *
  grind

theorem noReversal (knownNear : Prop) (knownFar : Prop) : ¬(knownNear ∧ knownFar) → strictRule rav knownNear → permissive «shmuel-(amora)» knownFar := by
  unfold strictRule permissive at *
  grind

end Talmud.NearbyUncertainty
