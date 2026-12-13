import VerifiedTalmud.Catalog

namespace Talmud.MajorityYears
open Catalog

/- SOURCE: Yoma 38b:15.
MODELING: Model only the antecedent of Hiyya bar Abba’s report from Yohanan. Fix a lifespan in whole years and assume sinlessness through the elapsed period. Do not treat the saying as a prediction model. -/

def majority (r p : Person) (elapsed life : Nat) := r=«rabbi-chiyya-b-abba» ∧ p=«rabbi-yochanan-b-napacha» ∧ life<2*elapsed

theorem change (a n : Nat) : ¬majority «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» a n ∧ majority «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» (a+1) n ↔ n=2*a ∨ n=2*a+1 := by
  unfold majority at *
  grind

theorem shift (a n : Nat) : majority «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» (a+1) (n+2) ↔ majority «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» a n := by
  unfold majority at *
  grind

end Talmud.MajorityYears
