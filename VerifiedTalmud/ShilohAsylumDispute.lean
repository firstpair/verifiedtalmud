import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Makkot 2:6:7-8. Rabbi Yohanan rejects the altar exception attributed to Rav and retains only the six cities.
MODEL: Compare the two accounts for otherwise eligible claimants. c denotes a city of refuge, s the Shiloh setting and t the altar top. Restrict attention to these cited alternatives.
-/
namespace Talmud.ShilohAsylumDispute
open Catalog

def test (v : Person) (c s t : Prop) := v=«rav» ∧ (c ∨ s ∧ t) ∨ v=«rabbi-yochanan-b-napacha» ∧ c

theorem criterion (c s t : Prop) :
    test «rav» c s t ∧ ¬test «rabbi-yochanan-b-napacha» c s t ↔ ¬c ∧ s ∧ t := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c s : Prop) :
    (test «rav» c s True ∧ ¬test «rav» c s False) ↔ ¬c ∧ s ∧ ¬test «rabbi-yochanan-b-napacha» c s True := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ShilohAsylumDispute
