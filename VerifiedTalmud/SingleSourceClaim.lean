import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SingleSourceClaim
open Catalog

/- SOURCE: Bekhorot 36a:5–6.
MODELING: The sole-source argument from Ile’a’s testimony example. Model support only from this route, without denying other possible grounds. No broader identification of Ile’a. -/

def support (prior : Prop) (firstborn : Prop) (blemish : Prop) := ¬prior ∧ firstborn ∧ blemish

def bareClaim (firstborn : Prop) (blemish : Prop) := firstborn ∧ blemish

def attribution5 : List String := ["א\"ר", "אילעא", "לא", "היו", "מוחזקין", "בו", "שהוא", "בכור", "ובא", "אחד", "ואמר", "שהוא", "בכור", "ומומו", "עמו", "נאמן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((attribution5.drop 1).take 1 = ["אילעא"]) else
  false

theorem priorEvidence (prior : Prop) (firstborn : Prop) (blemish : Prop) : (participant «rabbi-ilaa» = true) ∧
    (bareClaim firstborn blemish ∧ ¬support prior firstborn blemish ↔ prior ∧ firstborn ∧ blemish) := by
  refine ⟨by decide, ?_⟩
  unfold support bareClaim at *
  grind

theorem pairedDisclosure (prior : Prop) (firstborn : Prop) (blemish : Prop) : (participant «rabbi-ilaa» = true) ∧
    (¬prior → firstborn → (support prior firstborn blemish ↔ blemish)) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

end Talmud.SingleSourceClaim
