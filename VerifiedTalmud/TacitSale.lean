import VerifiedTalmud.Catalog

namespace Talmud.TacitSale
open Catalog

/- SOURCE: Bava Metzia 65a:10–11.
MODELING: Isolate Nahman’s distinction for an increased deferred price. ExplicitCost means the increase was expressly fixed for delay. -/

def tacit (p : Person) (earlier : Nat) (later : Nat) (explicitCost : Prop) := p=«rav-nachman-b-yaakov» ∧ earlier<later ∧ ¬explicitCost

def barred (earlier : Nat) (later : Nat) (explicitCost : Prop) := earlier<later ∧ explicitCost

theorem classification (earlier : Nat) (later : Nat) (explicitCost : Prop) : earlier<later → (tacit «rav-nachman-b-yaakov» earlier later explicitCost ↔ ¬barred earlier later explicitCost) := by
  unfold tacit barred at *
  grind

theorem priceAlone (earlier : Nat) (later : Nat) : earlier<later → tacit «rav-nachman-b-yaakov» earlier later False ∧ barred earlier later True := by
  unfold tacit barred at *
  grind

end Talmud.TacitSale
