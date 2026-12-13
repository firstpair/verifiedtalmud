import VerifiedTalmud.Catalog

namespace Talmud.MixedParticipationStages
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:3:6.
MODELING: Hold final participation mixed. Compare Eleazar's stated distinction with a separability criterion that would approve both because eligible participants can be distinguished. -/

def qualified (p : Person) (initialMixed : Prop) (finalMixed : Prop) := p=«rabbi-elazar-b-pedat» ∧ finalMixed ∧ ¬initialMixed

def separable (finalMixed : Prop) := finalMixed

theorem counterexampleClass (initialMixed : Prop) (finalMixed : Prop) : separable finalMixed ∧ ¬qualified «rabbi-elazar-b-pedat» initialMixed finalMixed ↔ finalMixed ∧ initialMixed := by
  unfold qualified separable at *
  grind

theorem sameFinish (finalMixed : Prop) : finalMixed → qualified «rabbi-elazar-b-pedat» False finalMixed ∧ ¬qualified «rabbi-elazar-b-pedat» True finalMixed := by
  unfold qualified at *
  grind

end Talmud.MixedParticipationStages
