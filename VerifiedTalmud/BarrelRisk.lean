import VerifiedTalmud.Catalog

namespace Talmud.BarrelRisk
open Catalog

/- SOURCE: Bava Metzia 64a:11.
MODELING: For Abaye’s four-dinar forward purchase assume the seller bears the entire souring risk and all price movement on sound wine falls to the buyer. Use nonnegative gains and losses. -/

def loss (p : Person) (sour : Bool) (price : Nat) := if p=abaye ∧ !sour then 4-price else 0
def gain (p : Person) (sour : Bool) (price : Nat) := if p=abaye ∧ !sour then price-4 else 0

theorem even (b : Bool) (n : Nat) : loss abaye b n = gain abaye b n ↔ b=true ∨ n=4 := by
  cases b <;> simp [loss,gain] <;> omega

theorem risk (a b : Nat) : (loss abaye false a>0 ∧ gain abaye false b>0) ↔ a<4 ∧ 4<b := by
  simp [loss,gain] <;> omega

end Talmud.BarrelRisk
