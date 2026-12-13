import VerifiedTalmud.Catalog

namespace Talmud.SerpentOwnership
open Catalog

/- SOURCE: Avodah Zarah 44a:6–7.
MODELING: The reply to Yose invokes Moses’ ownership. Owned means ownership by the worshippers. Necessity means a requirement arising from their prohibition alone. -/

def reply (p : Person) (owned : Prop) := p=«moses» ∧ ¬owned

def rule (owned : Prop) (prohibited : Prop) (necessary : Prop) := (prohibited → owned) ∧ (necessary → prohibited)

theorem noRequiredRemedy (owned : Prop) (prohibited : Prop) (necessary : Prop) : reply «moses» owned → rule owned prohibited necessary → ¬necessary ∧ ¬prohibited := by
  unfold reply rule at *
  grind

theorem disputedPremise (owned : Prop) (prohibited : Prop) (necessary : Prop) : reply «moses» owned → necessary → ¬rule owned prohibited necessary := by
  unfold reply rule at *
  grind

end Talmud.SerpentOwnership
