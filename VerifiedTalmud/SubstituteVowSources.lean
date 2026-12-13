import VerifiedTalmud.Catalog

namespace Talmud.SubstituteVowSources
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:1:2–3.
MODELING: Model two cited routes of derivation across the four classes. Repetition stands for the repeated wording in all four and analogy for both links from ordinary vows. -/

def direct (p : Person) (repetition : Prop) := p=Person.akiva ∧ repetition

def extended (p : Person) (utterance : Prop) (analogy : Prop) := p=«rabbi-yishmael-b-elisha» ∧ utterance ∧ analogy

theorem missingLinks (repetition : Prop) (utterance : Prop) (analogy : Prop) : utterance → (direct Person.akiva repetition ∧ ¬extended «rabbi-yishmael-b-elisha» utterance analogy ↔ repetition ∧ ¬analogy) := by
  unfold direct extended at *
  grind

theorem independentRoute (repetition : Prop) (utterance : Prop) (analogy : Prop) : ¬repetition → (¬direct Person.akiva repetition ∧ extended «rabbi-yishmael-b-elisha» utterance analogy ↔ utterance ∧ analogy) := by
  unfold direct extended at *
  grind

end Talmud.SubstituteVowSources
