import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 22b:16. Rami bar Rav Yud qualifies the rain exception geographically. Compare the general account at 22b:14. The preceding 22b:15 has a different English attribution, not used here.
MODEL: Compare whether excessive rain counts as a reason to sound the alarm. Treat the two locations in the passage as the universe.
-/
namespace Talmud.RainException
open Catalog

def alarm (v : Person) (abroad excess : Prop) :=
  excess ∧ abroad ∧ v = «rami-b-rav-yud»

theorem noUniformRule (policy : Prop → Prop) :
    ¬ ∀ abroad : Prop, (policy True ↔ alarm «rami-b-rav-yud» abroad True) := by
  intro h
  have a := h True
  have b := h False
  simp [alarm] at a b
  contradiction

theorem disagreement (d r : Prop) :
    (alarm «rami-b-rav-yud» d r ∧ ¬ alarm «rabbi-yochanan-b-napacha» d r) ↔ d ∧ r := by
  simp [alarm, «rami-b-rav-yud», «rabbi-yochanan-b-napacha»]
  grind

theorem consistency (r : Prop) :
    alarm «rami-b-rav-yud» False r ↔ alarm «rabbi-yochanan-b-napacha» False r := by
  simp [alarm]

end Talmud.RainException
