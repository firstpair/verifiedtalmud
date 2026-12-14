import VerifiedTalmud.Catalog

namespace Talmud.AdmissionCost
open Catalog

/- SOURCE: Bava Kamma 75a:17.
MODELING: Model Yohanan’s contrast between a confession incurring principal and a later confession incurring nothing. Prior is principal already established. Assume no excess and hold later testimony fixed. -/

def account (p : Person) (principal : Nat) (added : Nat) (prior : Nat) (exempt : Prop) := p=«rabbi-yochanan-b-napacha» ∧ prior≤principal ∧ prior+added=principal ∧ (exempt ↔ 0<added)

theorem financialDistinction (principal : Nat) (added : Nat) (prior : Nat) (exempt : Prop) : account «rabbi-yochanan-b-napacha» principal added prior exempt → (exempt ↔ prior<principal) := by
  unfold account at *
  grind

theorem priorRecovery (principal : Nat) (added : Nat) (prior : Nat) (exempt : Prop) : account «rabbi-yochanan-b-napacha» principal added prior exempt → ¬exempt → prior=principal ∧ added=0 := by
  unfold account at *
  grind

end Talmud.AdmissionCost
