import VerifiedTalmud.Catalog

namespace Talmud.ConditionalDeliveryFailure
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:1:7.
MODELING: Read the rule transmitted by Zeira as a one-way transfer of invalidity to conditional delivery. A positive verdict on delivery excludes its invalidity. -/

def rule (p : Person) (invalidClause : Prop) (invalidDelivery : Prop) := p=«rav-zera» ∧ (invalidClause → invalidDelivery)

def decision (invalidDelivery : Prop) (valid : Prop) := valid ↔ ¬invalidDelivery

theorem positiveDeliveryConstrainsTerms (invalidClause : Prop) (invalidDelivery : Prop) (valid : Prop) : rule «rav-zera» invalidClause invalidDelivery → decision invalidDelivery valid → valid → ¬invalidClause := by
  unfold rule decision at *
  grind

theorem negativeVerdictLeavesCauseUnknown (invalidDelivery : Prop) (valid : Prop) : decision invalidDelivery valid → ¬valid → rule «rav-zera» True invalidDelivery ∧ rule «rav-zera» False invalidDelivery := by
  unfold rule decision at *
  grind

end Talmud.ConditionalDeliveryFailure
