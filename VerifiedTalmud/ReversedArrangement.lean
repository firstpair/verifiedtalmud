import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 111a:10-11. Rav Dimi of Nehardea reverses the two reported rulings and contrasts the levels of prohibition.
MODEL: Restrict to the two cited arrangements and compare the paired verdicts only.
-/
namespace Talmud.ReversedArrangement
open Catalog

def test (v : Person) (udder allowed : Prop) := v=«rav-dimi-of-nehardea» ∧ (udder ↔ allowed)

theorem contrast (u a : Prop) (h : test «rav-dimi-of-nehardea» u a) :
    test «rav-dimi-of-nehardea» (¬u) (¬a) ∧ ¬test «rav-dimi-of-nehardea» (¬u) a := by
  simp [test] at * <;> grind

theorem identify (u : Prop) :
    ¬(test «rav-dimi-of-nehardea» u True ↔ test «rav-dimi-of-nehardea» u False) ∧ ¬(test «rav-dimi-of-nehardea» u u ↔ test «rav-dimi-of-nehardea» u (¬u)) := by
  simp [test] at * <;> grind

end Talmud.ReversedArrangement
