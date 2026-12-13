import VerifiedTalmud.Catalog

namespace Talmud.AkkoPrices
open Catalog

/- SOURCE: Avodah Zarah 34b:4–5.
MODELING: Abba of Acre quotes one luma for stew versus four for wine per equal measure. Hold these prices fixed. The Tyre objection challenges that premise. -/

def cost (p : Person) (stew wine : Nat) := if p=«rabbi-abba-from-acre» then stew+4*wine else 0

theorem premium (s w : Nat) : cost «rabbi-abba-from-acre» s w=cost «rabbi-abba-from-acre» (s+w) 0+3*w := by
  simp [cost]; omega

theorem constant (s w : Nat) : cost «rabbi-abba-from-acre» s w≤s+w ↔ w=0 := by
  simp [cost]; omega

end Talmud.AkkoPrices
