import VerifiedTalmud.Catalog

namespace Talmud.PoultryInference
open Catalog

/- SOURCE: Chullin 57a:6.
MODELING: The passage infers the contrary claim from Rabbi Yohanan's positive description when it is taken to answer a denial. Separate that contextual premise from the affirmation itself. -/

def statement (p : Person) (affirmed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ affirmed

def response (affirmed : Prop) (contrary : Prop) (answersDenial : Prop) := answersDenial → affirmed → contrary

theorem attributionPremise (affirmed : Prop) (contrary : Prop) (answersDenial : Prop) : statement «rabbi-yochanan-b-napacha» affirmed → response affirmed contrary answersDenial → answersDenial → contrary := by
  unfold statement response at *
  grind

theorem logicalLimitation (affirmed : Prop) (contrary : Prop) (answersDenial : Prop) : statement «rabbi-yochanan-b-napacha» affirmed → ¬contrary → (response affirmed contrary answersDenial ↔ ¬answersDenial) := by
  unfold statement response at *
  grind

end Talmud.PoultryInference
