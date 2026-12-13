import VerifiedTalmud.Catalog

namespace Talmud.WidowContinuingJurisdiction
open Catalog

/- SOURCE: Arakhin 22a:10–11.
MODELING: Use Shmuel's forfeiture of maintenance on a court claim and the reply allowing completion of proceedings already undertaken. -/

def loss (p : Person) (claims : Prop) (support : Prop) := p=«shmuel-(amora)» ∧ (claims → ¬support)

def process (begun : Prop) (continues : Prop) := begun → continues

theorem failedNecessity (claims : Prop) (support : Prop) (begun : Prop) (continues : Prop) : loss «shmuel-(amora)» claims support → process begun continues → claims → begun → ¬(continues → support) := by
  unfold loss process at *
  grind

theorem costOfRetainingNecessity (claims : Prop) (support : Prop) (begun : Prop) (continues : Prop) : loss «shmuel-(amora)» claims support → process begun continues → (continues → support) → claims → ¬begun ∧ ¬continues := by
  unfold loss process at *
  grind

end Talmud.WidowContinuingJurisdiction
