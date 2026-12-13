import VerifiedTalmud.Catalog

namespace Talmud.GinzakJarInterval
open Catalog

/- SOURCE: Taanit 11b:7–8.
MODELING: Represent Mar Ukva's reported answer from the study hall by completed months since the relevant use, treating twelve full months as meeting the reported time condition. -/

def timeTest (p : Person) (elapsed : Nat) := p=«mar-ukva» ∧ 12≤elapsed

theorem firstQualifyingMonth (elapsed : Nat) : (¬timeTest «mar-ukva» elapsed ∧ timeTest «mar-ukva» (elapsed+1)) ↔ elapsed=11 := by
  unfold timeTest at *
  grind

theorem inventoryWaitingTime (elapsed : Nat) (added : Nat) : ∀ other : Nat, (timeTest «mar-ukva» (elapsed+added) ∧ timeTest «mar-ukva» (other+added) ↔ 12-elapsed≤added ∧ 12-other≤added) := by
  unfold timeTest at *
  grind

end Talmud.GinzakJarInterval
