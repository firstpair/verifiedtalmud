import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 56b:5. The baraita supporting Rabbi Yoḥanan gives blood a sunset deadline. The meat deadline shifts from dawn to the following sunset for the longer offering.
MODEL: Use ordered offsets from first sunset. Track temporal grounds only for a contemplated use, not all conditions of invalidation.
-/
namespace Talmud.OneDayDeadlines
open Catalog

def test (v : Person) (twoDays meat : Bool) (dawn sunset time : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (if meat then (if twoDays then sunset else dawn) else 0)≤time

theorem divergence (d s t : Nat) :
    (test «rabbi-yochanan-b-napacha» false true d s t ∧ ¬test «rabbi-yochanan-b-napacha» true true d s t) ↔ d≤t ∧ t<s := by
  simp [test] at * <;> omega

theorem contrast (d s t : Nat) (h : d<s) :
    (test «rabbi-yochanan-b-napacha» true false d s t ∧ ¬test «rabbi-yochanan-b-napacha» false true d s t ∧ ¬test «rabbi-yochanan-b-napacha» true true d s t) ↔ t<d := by
  simp [test] at * <;> omega

end Talmud.OneDayDeadlines
