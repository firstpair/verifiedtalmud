import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 2b:5-8. Rabbi Yehuda gives sunrise and the reply offers dawn as the other reading rather than night.
MODEL: Assume dawn strictly before sunrise. Compare the labor markers only in the daylight interval beginning at dawn, leaving the later challenge open.
-/
namespace Talmud.DaylightLaborPartition
open Catalog

def test (v : Person) (r : Prop) (d s t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (d<s ∧ d≤t ∧ (¬r ∨ s≤t))

theorem criterion (d s t : Nat) :
    test «rabbi-yehudah-b-ilai» False d s t ∧ ¬test «rabbi-yehudah-b-ilai» True d s t ↔ d≤t ∧ t<s := by
  simp [test] at * <;> grind

theorem boundary (d s t k : Nat) (q : test «rabbi-yehudah-b-ilai» False d s t) :
    test «rabbi-yehudah-b-ilai» True d s (t+k) ↔ s-t≤k := by
  simp [test] at * <;> grind

end Talmud.DaylightLaborPartition
