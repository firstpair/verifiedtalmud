import VerifiedTalmud.Catalog

namespace Talmud.MonthlyCalculation
open Catalog

/- SOURCE: Sanhedrin 10b:6–7.
MODELING: Ashi reads the three as calculation. Eliezer denies formal monthly sanctification both on and off schedule. Test a panel against that distinction. -/

def calculation (p : Person) (judges : Nat) := p=«rav-ashi» ∧ judges=3

def noRite (p : Person) (onTime : Prop) (rite : Prop) := p=Person.eliezer ∧ (onTime → ¬rite) ∧ (¬onTime → ¬rite)

theorem noInferenceToRite (judges : Nat) (onTime : Prop) (rite : Prop) : calculation «rav-ashi» judges → noRite Person.eliezer onTime rite → ¬rite := by
  unfold calculation noRite at *
  grind

theorem scheduleIndependence (onTime : Prop) (rite : Prop) : noRite Person.eliezer onTime rite ↔ noRite Person.eliezer (¬onTime) rite := by
  unfold noRite at *
  grind

end Talmud.MonthlyCalculation
