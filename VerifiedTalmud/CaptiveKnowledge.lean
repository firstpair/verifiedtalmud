import VerifiedTalmud.Catalog

namespace Talmud.CaptiveKnowledge
open Catalog

/- SOURCE: Shabbat 68b:5–6.
MODELING: Model the prior-knowledge necessity used in the reply for Johanan and Lakish. Restrict the opposing liability claim to the captive example. -/

def reply (p : Person) (knew : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liable → knew)

def exampleCase (liable : Prop) (captive : Prop) := captive → liable

theorem objection (knew : Prop) (liable : Prop) (captive : Prop) : reply «rabbi-yochanan-b-napacha» knew liable → exampleCase liable captive → captive → knew := by
  unfold reply exampleCase at *
  grind

theorem possibleResponses (knew : Prop) (liable : Prop) (captive : Prop) : ¬knew → (reply «rabbi-yochanan-b-napacha» knew liable ∧ exampleCase liable captive ↔ ¬captive ∧ ¬liable) := by
  unfold reply exampleCase at *
  grind

end Talmud.CaptiveKnowledge
