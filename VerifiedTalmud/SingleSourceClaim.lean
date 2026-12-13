import VerifiedTalmud.Catalog

namespace Talmud.SingleSourceClaim
open Catalog

/- SOURCE: Bekhorot 36a:5–6.
MODELING: The sole-source argument from Ile’a’s testimony example. Model support only from this route, without denying other possible grounds. No broader identification of Ile’a. -/

def support (prior : Prop) (firstborn : Prop) (blemish : Prop) := ¬prior ∧ firstborn ∧ blemish

def bareClaim (firstborn : Prop) (blemish : Prop) := firstborn ∧ blemish

theorem priorEvidence (prior : Prop) (firstborn : Prop) (blemish : Prop) : bareClaim firstborn blemish ∧ ¬support prior firstborn blemish ↔ prior ∧ firstborn ∧ blemish := by
  unfold support bareClaim at *
  grind

theorem pairedDisclosure (prior : Prop) (firstborn : Prop) (blemish : Prop) : ¬prior → firstborn → (support prior firstborn blemish ↔ blemish) := by
  unfold support at *
  grind

end Talmud.SingleSourceClaim
