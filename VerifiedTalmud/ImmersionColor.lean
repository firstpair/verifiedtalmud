import VerifiedTalmud.Catalog

namespace Talmud.ImmersionColor
open Catalog

/- SOURCE: Zevachim 78b:6.
MODELING: Compare Judah’s hypothetical red-wine fading test with a strict majority of water. Treat color as independent and compare only the favorable-color discrepancy. -/

def immersionColor (p : Person) (water : Nat) (liquid : Nat) (fades : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (fades ∧ 2*water≤water+liquid)

theorem criterion (water : Nat) (liquid : Nat) (fades : Prop) : immersionColor «rabbi-yehudah-b-ilai» water liquid fades ↔ fades ∧ water≤liquid := by
  unfold immersionColor at *
  grind

theorem consequence (water : Nat) (liquid : Nat) (fades : Prop) : immersionColor «rabbi-yehudah-b-ilai» water liquid fades ∧ ¬immersionColor «rabbi-yehudah-b-ilai» (water+1) liquid fades ↔ fades ∧ water=liquid := by
  unfold immersionColor at *
  grind

end Talmud.ImmersionColor
