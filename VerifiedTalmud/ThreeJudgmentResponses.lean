import VerifiedTalmud.Catalog

namespace Talmud.ThreeJudgmentResponses
open Catalog

/- SOURCE: Zevachim 115b:15.
MODELING: Limit Yohanan's interpretation to the stated circumstance of judgment among the holy and three responses, without supposing each response has a unique cause. -/

def reading (p : Person) (judgment : Prop) (awe : Prop) (exaltation : Prop) (praise : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (judgment → awe ∧ exaltation ∧ praise)

theorem twoResponsesInsufficient (judgment : Prop) (awe : Prop) (exaltation : Prop) (praise : Prop) : reading «rabbi-yochanan-b-napacha» judgment awe exaltation praise → awe → praise → ¬exaltation → ¬judgment := by
  unfold reading at *
  grind

theorem evidenceDoesNotDetermineOrigin (awe : Prop) (exaltation : Prop) (praise : Prop) : awe → exaltation → praise → reading «rabbi-yochanan-b-napacha» True awe exaltation praise ∧ reading «rabbi-yochanan-b-napacha» False awe exaltation praise := by
  unfold reading at *
  grind

end Talmud.ThreeJudgmentResponses
