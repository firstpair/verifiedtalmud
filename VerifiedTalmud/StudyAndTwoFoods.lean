import VerifiedTalmud.Catalog

namespace Talmud.StudyAndTwoFoods
open Catalog

/- SOURCE: Pesachim 49b:3.
MODELING: Represent only Rabbi's stated positive and negative branches for the two food classes. No practical ruling is inferred. -/

def rule (p : Person) (studies : Prop) (beast : Prop) (bird : Prop) := p=rabi ∧ (studies → beast ∧ bird) ∧ (¬studies → ¬beast ∧ ¬bird)

theorem noSplitVerdict (studies : Prop) (beast : Prop) (bird : Prop) : rule rabi studies beast bird → (beast ↔ bird) := by
  unfold rule at *
  grind

theorem recoveringThePremise (studies : Prop) (beast : Prop) (bird : Prop) : rule rabi studies beast bird → (beast ∨ bird ↔ studies) ∧ (¬beast ∨ ¬bird ↔ ¬studies) := by
  unfold rule at *
  grind

end Talmud.StudyAndTwoFoods
