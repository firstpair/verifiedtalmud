import VerifiedTalmud.Catalog

namespace Talmud.ExpertPresumptionBoundary
open Catalog

/- SOURCE: Chullin 12a:5–7.
MODELING: Treat the majority inference as a presumption for an unknown person only. One successful observed act is compatible with a later failure. Restrict to disjoint knowledge states. -/

def presume (unknown : Prop) (knownNovice : Prop) := unknown ∧ ¬knownNovice

def shortcut (unknown : Prop) (firstCorrect : Prop) := unknown ∨ firstCorrect

def successful (firstCorrect : Prop) (secondCorrect : Prop) := firstCorrect ∧ secondCorrect

theorem unjustifiedExtension (unknown : Prop) (knownNovice : Prop) (firstCorrect : Prop) : ¬(unknown ∧ knownNovice) → (shortcut unknown firstCorrect ∧ ¬presume unknown knownNovice ↔ ¬unknown ∧ firstCorrect) := by
  unfold presume shortcut at *
  grind

theorem missingGuarantee (unknown : Prop) (knownNovice : Prop) (firstCorrect : Prop) (secondCorrect : Prop) : knownNovice → firstCorrect → ¬presume unknown knownNovice ∧ (successful firstCorrect secondCorrect ↔ secondCorrect) := by
  unfold presume successful at *
  grind

end Talmud.ExpertPresumptionBoundary
