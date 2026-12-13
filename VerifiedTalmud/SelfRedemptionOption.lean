import VerifiedTalmud.Catalog

namespace Talmud.SelfRedemptionOption
open Catalog

/- SOURCE: Gittin 38b:11.
MODELING: Count routes to freedom in the baraita on consecrated property. Rabbi treats self-payment as a sale to the person and adds that route. -/

def ordinary (thirdParty : Prop) (thirdFrees : Prop) := thirdParty ∧ thirdFrees

def extended (p : Person) (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) := p=rabi ∧ ((thirdParty ∧ thirdFrees) ∨ pays)

theorem distinctPath (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) : ¬thirdParty → (extended rabi thirdParty thirdFrees pays ↔ pays) ∧ ¬ordinary thirdParty thirdFrees := by
  unfold ordinary extended at *
  grind

theorem uncompletedSale (thirdParty : Prop) (thirdFrees : Prop) (pays : Prop) : thirdParty → ¬thirdFrees → (¬(ordinary thirdParty thirdFrees ↔ extended rabi thirdParty thirdFrees pays) ↔ pays) := by
  unfold ordinary extended at *
  grind

end Talmud.SelfRedemptionOption
