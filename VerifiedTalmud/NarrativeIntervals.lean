import VerifiedTalmud.Catalog

namespace Talmud.NarrativeIntervals
open Catalog

/- SOURCE: Niddah 27a:2–3.
MODELING: Keep the ten-day narrative and the twenty-three or twenty-four day reports separate. Compare elapsed intervals between ordered events as textual evidence only. -/

def interval (p : Person) (start stop : Nat) :=
 (p=«shmuel-(amora)» ∧ stop=start+10) ∨ (p=«rabbi-yochanan-b-napacha» ∧ stop=start+23) ∨ (p=«rav-yosef-b-chiyya» ∧ stop=start+24)

theorem correction (s a b : Nat) (h : interval «rabbi-yochanan-b-napacha» s a) (k : interval «rav-yosef-b-chiyya» s b) : b=a+1 := by
  have x : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have y : «rav-yosef-b-chiyya» ≠ «shmuel-(amora)» := by decide
  have z : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold interval at *; grind

theorem difference (s a b : Nat) (h : interval «rabbi-yochanan-b-napacha» s a) (k : interval «shmuel-(amora)» s b) : a=b+13 := by
  have x : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  have y : «rav-yosef-b-chiyya» ≠ «shmuel-(amora)» := by decide
  have z : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold interval at *; grind

end Talmud.NarrativeIntervals
