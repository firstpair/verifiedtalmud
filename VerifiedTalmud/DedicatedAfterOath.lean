import VerifiedTalmud.Catalog

namespace Talmud.DedicatedAfterOath
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 8:3:3.
MODELING: Use Zeira’s two decisions with loss and theft as alternatives. Compare the reported Jacob variant on theft without identifying a generation. -/

def primary (p : Person) (theft : Prop) (dedicated : Prop) := p=«rav-zera» ∧ (dedicated ↔ ¬theft)

def variant (theft : Prop) (dedicated : Prop) := theft → dedicated

theorem jointReading (theft : Prop) (dedicated : Prop) : primary «rav-zera» theft dedicated ∧ variant theft dedicated ↔ ¬theft ∧ dedicated := by
  unfold primary variant at *
  grind

theorem failureDiagnostic (theft : Prop) (dedicated : Prop) : primary «rav-zera» theft dedicated → (¬dedicated ↔ ¬variant theft dedicated) := by
  unfold primary variant at *
  grind

end Talmud.DedicatedAfterOath
