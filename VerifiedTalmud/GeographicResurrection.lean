import VerifiedTalmud.Catalog

namespace Talmud.GeographicResurrection
open Catalog

/- SOURCE: Ketubot 111a:16–17.
MODELING: Test only Eleazar's geographical distinction and the proposed expansive reading in Abba bar Memel's objection. This is a comparison of interpretations, not a historical prediction. -/

def limited (p : Person) (inLand : Prop) (rises : Prop) := p=«rabbi-elazar-b-pedat» ∧ (rises ↔ inLand)

def expansive (rises : Prop) := rises

theorem sharedInstances (inLand : Prop) (rises : Prop) : limited «rabbi-elazar-b-pedat» inLand rises ∧ expansive rises ↔ rises ∧ inLand := by
  unfold limited expansive at *
  grind

theorem whereObservationsWouldDiffer (inLand : Prop) (rises : Prop) : ¬inLand → (limited «rabbi-elazar-b-pedat» inLand rises ↔ ¬expansive rises) := by
  unfold limited expansive at *
  grind

end Talmud.GeographicResurrection
