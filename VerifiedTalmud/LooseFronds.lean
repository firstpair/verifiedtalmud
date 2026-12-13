import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 29b:4. Rabbi Yehuda calls for binding separated leaves above. The Mishnah also distinguishes broken leaves and a length condition.
MODEL: Test conformity with the added instruction rather than asserting invalidity. Assume other requirements met, with the size test supplied separately.
-/
namespace Talmud.LooseFronds
open Catalog

def test (v : Person) (size separated bound : Prop) := v=«rabbi-yehudah-b-ilai» ∧ size ∧ (separated → bound)

theorem supplement (s a b : Prop) :
    (s ∧ ¬test «rabbi-yehudah-b-ilai» s a b) ↔ s ∧ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem repair (s a : Prop) :
    (test «rabbi-yehudah-b-ilai» s a True ∧ ¬test «rabbi-yehudah-b-ilai» s a False) ↔ s ∧ a := by
  simp [test] at * <;> grind

end Talmud.LooseFronds
