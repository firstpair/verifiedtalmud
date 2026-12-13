import VerifiedTalmud.Catalog

namespace Talmud.IndividualWindow
open Catalog

/- SOURCE: Yevamot 105a:18.
MODELING: Rabba bar Avuha’s ten days counted inclusively from day one of Tishri. Test only inclusion in the named period. -/

def inside (p : Person) (day : Nat) := p=«rabbah-b-avuha» ∧ 1≤day ∧ day≤10

theorem remainingDelay (day : Nat) (wait : Nat) : inside «rabbah-b-avuha» day → (inside «rabbah-b-avuha» (day+wait) ↔ wait≤10-day) := by
  unfold inside at *
  grind

theorem lastDay (day : Nat) : inside «rabbah-b-avuha» day ∧ ¬inside «rabbah-b-avuha» (day+1) ↔ day=10 := by
  unfold inside at *
  grind

end Talmud.IndividualWindow
