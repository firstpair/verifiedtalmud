import VerifiedTalmud.Catalog

namespace Talmud.CalfGlosses
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:5.
MODELING: The two variants are arguments for glosses, not proof of unique meaning. Count only support from the cited spelling. -/

def tablet (p : Person) (nun : Prop) := p=«rav-chisda» ∧ nun

def yoke (p : Person) (lamed : Prop) := p=«rav-huna» ∧ lamed

def third (p : Person) (lamed : Prop) := p=«abba-b-rab-huna» ∧ lamed

theorem sharedEvidence (lamed : Prop) : ¬(yoke «rav-huna» lamed ∧ ¬third «abba-b-rab-huna» lamed) ∧ ¬(third «abba-b-rab-huna» lamed ∧ ¬yoke «rav-huna» lamed) := by
  unfold yoke third at *
  grind

theorem singleVariant (nun : Prop) (lamed : Prop) : (nun ↔ ¬lamed) → ((tablet «rav-chisda» nun ∧ ¬yoke «rav-huna» lamed) ∨ (¬tablet «rav-chisda» nun ∧ yoke «rav-huna» lamed ∧ third «abba-b-rab-huna» lamed)) := by
  unfold tablet yoke third at *
  grind

end Talmud.CalfGlosses
