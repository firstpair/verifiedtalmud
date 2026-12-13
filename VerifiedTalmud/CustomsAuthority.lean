import VerifiedTalmud.Catalog

namespace Talmud.CustomsAuthority
open Catalog

/- SOURCE: Bava Kamma 113a:14–15.
MODELING: Compare the two explanations restricting the customs case to an irregular collector. Appointment and a fixed rate are independent. -/

def rateTest (p : Person) (fixedRate : Prop) := p=«shmuel-(amora)» ∧ ¬fixedRate

def authorityTest (appointed : Prop) := ¬appointed

theorem divergentReadings (fixedRate : Prop) (appointed : Prop) : ¬(rateTest «shmuel-(amora)» fixedRate ↔ authorityTest appointed) ↔ ¬(fixedRate ↔ appointed) := by
  unfold rateTest authorityTest at *
  grind

theorem sharedException (fixedRate : Prop) (appointed : Prop) : rateTest «shmuel-(amora)» fixedRate ∧ authorityTest appointed ↔ ¬fixedRate ∧ ¬appointed := by
  unfold rateTest authorityTest at *
  grind

end Talmud.CustomsAuthority
