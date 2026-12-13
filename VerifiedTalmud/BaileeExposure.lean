import VerifiedTalmud.Catalog

namespace Talmud.BaileeExposure
open Catalog

/- SOURCE: Bava Kamma 105b:7–10.
MODELING: Restrict Rava’s answer to the bailee defense. Exposure means potential payment avoided by the oath if no immediate return. Exclude other causes of liability. -/

def liableCase (p : Person) (claims : Prop) (returned : Prop) (exposed : Prop) := p=rava ∧ claims ∧ exposed ∧ ¬returned

def broad (claims : Prop) := claims

theorem conflictClass (claims : Prop) (returned : Prop) (exposed : Prop) : broad claims ∧ ¬liableCase rava claims returned exposed ↔ claims ∧ (returned ∨ ¬exposed) := by
  unfold liableCase broad at *
  grind

theorem testingTheDistinction (claims : Prop) (returned : Prop) (exposed : Prop) : claims → exposed → (¬liableCase rava claims returned exposed ↔ returned) := by
  unfold liableCase at *
  grind

end Talmud.BaileeExposure
