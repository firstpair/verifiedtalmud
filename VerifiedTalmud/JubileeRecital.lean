import VerifiedTalmud.Catalog

namespace Talmud.JubileeRecital
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:9:5.
MODELING: Adopt the closing clarification that both require bringing. The dispute concerns reciting with the first fruits of a purchased field under Jubilee. Model exact compliance with each stated pair of actions. -/

def follows (p : Person) (bring readText : Prop) :=
  bring ∧ (readText ↔ p=«rabbi-yochanan-b-napacha»)

theorem union (b r : Prop) : (follows «rabbi-yochanan-b-napacha» b r ∨ follows «rabbi-shimon-b-lakish» b r) ↔ b := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold follows
  grind

theorem neither (b r : Prop) : (¬follows «rabbi-yochanan-b-napacha» b r ∧ ¬follows «rabbi-shimon-b-lakish» b r) ↔ ¬b := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold follows
  grind

end Talmud.JubileeRecital
