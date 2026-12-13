import VerifiedTalmud.Catalog

namespace Talmud.StudentTopup
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:12.
MODELING: Scale Rabbi’s 199 and 200 by positive integral ticks per dinar. Bound the small expense by one dinar without selecting a conversion for the carat. -/

def restored (p : Person) (dinar : Nat) (spent : Nat) := p=rabi ∧ 200*dinar-spent<200*dinar

theorem eligibilityReversal (dinar : Nat) (spent : Nat) : 0<dinar → (restored rabi dinar spent ↔ 0<spent) := by
  unfold restored at *
  grind

theorem partialReversal (dinar : Nat) (spent : Nat) : 0<spent → spent<dinar → restored rabi dinar spent ∧ 199*dinar<200*dinar-spent := by
  unfold restored at *
  grind

end Talmud.StudentTopup
