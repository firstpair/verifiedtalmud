import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 28a:11. Rabbi Yehuda distinguishes the additional consequence during Passover from the common prohibition on either side.
MODEL: For a single act assume the three named time classes are exhaustive and disjoint. Compare the two consequences without extending the ruling to other parties or ownership.
-/
namespace Talmud.LeavenTemporalScope
open Catalog

def test (v : Person) (b i a m : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (((b ∧ ¬i ∧ ¬a) ∨ (i ∧ ¬b ∧ ¬a) ∨ (a ∧ ¬b ∧ ¬i)) ∧ (m ↔ i))

theorem criterion (b i a m : Prop) (h : test «rabbi-yehudah-b-ilai» b i a m) :
    ¬m ↔ (b ↔ ¬a) := by
  simp [test] at * <;> grind

theorem boundary (b i a m : Prop) (h : test «rabbi-yehudah-b-ilai» b i a m) :
    test «rabbi-yehudah-b-ilai» a i b m ∧ (m → ¬b ∧ ¬a) := by
  simp [test] at * <;> grind

end Talmud.LeavenTemporalScope
