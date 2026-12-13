import VerifiedTalmud.Catalog

namespace Talmud.TwoTextualDetails
open Catalog

/- SOURCE: Niddah 24b:15–16.
MODELING: Treat the fullness and color inferences as premises of the Gemara's textual argument only. Do not infer a medical rule or disambiguate Rav Adda's namesakes. -/

def ravaProof (p : Person) (dissolved : Prop) (full : Prop) := p=rava ∧ (dissolved → ¬full)

def otherProof (dissolved : Prop) (varied : Prop) := dissolved → ¬varied

theorem independentExclusions (dissolved : Prop) (full : Prop) (varied : Prop) : ravaProof rava dissolved full → otherProof dissolved varied → full ∨ varied → ¬dissolved := by
  unfold ravaProof otherProof at *
  grind

theorem countermodelBoundary (dissolved : Prop) (full : Prop) (varied : Prop) : dissolved → (ravaProof rava dissolved full ∧ otherProof dissolved varied ↔ ¬full ∧ ¬varied) := by
  unfold ravaProof otherProof at *
  grind

end Talmud.TwoTextualDetails
