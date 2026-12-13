import VerifiedTalmud.Catalog

namespace Talmud.FailedExchange
open Catalog

/- SOURCE: Kiddushin 53b:5–6.
MODELING: Ḥisda’s reply on mistaken use of consecrated money denies acquisition in both settings. Treat deconsecration through the transaction as requiring that transaction to take effect. -/

def failedExchange (p : Person) (betrothed : Prop) (bought : Prop) (released : Prop) := p=«rav-chisda» ∧ (¬betrothed ∧ ¬bought ∧ (released → betrothed ∨ bought))

theorem criterion (betrothed : Prop) (bought : Prop) (released : Prop) (h : failedExchange «rav-chisda» betrothed bought released) : ¬released := by
  unfold failedExchange at *
  grind

theorem consequence (betrothed : Prop) (bought : Prop) : ¬failedExchange «rav-chisda» betrothed bought True := by
  unfold failedExchange at *
  grind

end Talmud.FailedExchange
