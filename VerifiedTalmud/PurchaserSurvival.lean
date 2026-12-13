import VerifiedTalmud.Catalog

namespace Talmud.PurchaserSurvival
open Catalog

/- SOURCE: Bava Kamma 88b:5–6.
MODELING: Under Yohanan the son must survive to receive the property. Lakish instead accepts the disputed prior-death case. Model a sale preceding both deaths. -/

def early (p : Person) (sale : Nat) (son : Nat) (father : Nat) := p=«rabbi-shimon-b-lakish» ∧ sale<son ∧ son<father

def ordinary (p : Person) (sale : Nat) (son : Nat) (father : Nat) := p=«rabbi-yochanan-b-napacha» ∧ sale<father ∧ father<son

theorem chronologicalAlternatives (sale : Nat) (son : Nat) (father : Nat) : early «rabbi-shimon-b-lakish» sale son father ∨ ordinary «rabbi-yochanan-b-napacha» sale son father ↔ sale<son ∧ sale<father ∧ son≠father := by
  unfold early ordinary at *
  grind

theorem priorDeathGap (sale : Nat) (son : Nat) (father : Nat) : early «rabbi-shimon-b-lakish» sale son father → sale+2≤father ∧ ¬ordinary «rabbi-yochanan-b-napacha» sale son father := by
  unfold early ordinary at *
  grind

end Talmud.PurchaserSurvival
