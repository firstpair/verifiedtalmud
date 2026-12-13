import VerifiedTalmud.Catalog

namespace Talmud.PersistentOrdination
open Catalog

/- SOURCE: Sanhedrin 14a:8.
MODELING: Model Yohanan's repeated unsuccessful attempts concerning the pair as joint occasions, without enumerating individual persons twice. Take persistence to include more than one occasion. -/

def history (p : Person) (attempts : Nat) (successes : Nat) (failures : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 2≤attempts ∧ successes=0 ∧ attempts=successes+failures

theorem repeatedFailure (attempts : Nat) (successes : Nat) (failures : Nat) : history «rabbi-yochanan-b-napacha» attempts successes failures → failures=attempts ∧ 1<failures := by
  unfold history at *
  grind

theorem laterSuccessWouldBeDistinct (attempts : Nat) (successes : Nat) (failures : Nat) : history «rabbi-yochanan-b-napacha» attempts successes failures → ∀ n k : Nat, failures≤k → n=k+1 → attempts<n := by
  unfold history at *
  grind

end Talmud.PersistentOrdination
