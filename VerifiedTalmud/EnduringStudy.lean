import VerifiedTalmud.Catalog

namespace Talmud.EnduringStudy
open Catalog

/- SOURCE: Gittin 57b:22.
MODELING: Lakish’s necessary condition taken figuratively as devotion to study. Apply to retention of two teachings, avoiding any converse. -/

def retention (p : Person) (first : Prop) (second : Prop) (dedicated : Prop) := p=«rabbi-shimon-b-lakish» ∧ (first → dedicated) ∧ (second → dedicated)

theorem jointLoss (first : Prop) (second : Prop) (dedicated : Prop) : retention «rabbi-shimon-b-lakish» first second dedicated → ¬dedicated → ¬first ∧ ¬second := by
  unfold retention at *
  grind

theorem noSufficiency (dedicated : Prop) : dedicated → retention «rabbi-shimon-b-lakish» True False dedicated ∧ retention «rabbi-shimon-b-lakish» False True dedicated := by
  unfold retention at *
  grind

end Talmud.EnduringStudy
