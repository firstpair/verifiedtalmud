import VerifiedTalmud.Catalog

namespace Talmud.ThoughtException
open Catalog

/- SOURCE: Shabbat 150a:7–8.
MODELING: Yohanan distinguishes speech and thought. The reply invokes a separate place restriction for sacred thought in the bathhouse or privy. Test the two independent grounds only. -/

def thoughtException (p : Person) (restrictedSpeech : Prop) (sacredThought : Prop) (bath : Prop) (privy : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (restrictedSpeech ∨ (sacredThought ∧ (bath ∨ privy)))

theorem criterion (sacredThought : Prop) (bath : Prop) (privy : Prop) : thoughtException «rabbi-yochanan-b-napacha» False sacredThought bath privy ↔ sacredThought ∧ (bath ∨ privy) := by
  unfold thoughtException at *
  grind

theorem consequence (restrictedSpeech : Prop) (sacredThought : Prop) : thoughtException «rabbi-yochanan-b-napacha» restrictedSpeech sacredThought True False ∧ ¬thoughtException «rabbi-yochanan-b-napacha» restrictedSpeech sacredThought False False ↔ ¬restrictedSpeech ∧ sacredThought := by
  unfold thoughtException at *
  grind

end Talmud.ThoughtException
