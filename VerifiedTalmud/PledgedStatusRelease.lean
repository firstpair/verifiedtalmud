import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:2:16. Rav includes either holder as able to free. Yoḥanan restricts the power to the original master.
MODEL: Compare effective release when either or both act, without inferring any wider title or resolving the financial bond.
-/
namespace Talmud.PledgedStatusRelease
open Catalog

def test (v : Person) (first second : Prop) := v=«rav» ∧ (first ∨ second) ∨ v=«rabbi-yochanan-b-napacha» ∧ first

theorem criterion (f s : Prop) :
    test «rav» f s ∧ ¬test «rabbi-yochanan-b-napacha» f s ↔ ¬f ∧ s := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f : Prop) :
    (∀ s : Prop, test «rav» f s ↔ test «rabbi-yochanan-b-napacha» f s) ↔ f := by
  constructor
  · intro h
    simpa [test,«rav»,«rabbi-yochanan-b-napacha»] using (h True).mp (by simp [test,«rav»,«rabbi-yochanan-b-napacha»])
  · intro h s
    simp [test,«rav»,«rabbi-yochanan-b-napacha»,h]

end Talmud.PledgedStatusRelease
