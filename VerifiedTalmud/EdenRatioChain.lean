import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:1:23. Rabbi Yehuda extends the stated span even to the trunk. Two successive sixtieths link tree, garden and Eden.
MODEL: Read all three dimensions on one linear scale in travel years, conditionally on applying those ratios to the trunk.
-/
namespace Talmud.EdenRatioChain
open Catalog

def test (v : Person) (t g e : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (g=60*t ∧ e=60*g)

theorem criterion (t g e : Nat) (h : test «rabbi-yehudah-b-ilai» t g e) :
    e=3600*t ∧ e-g=3540*t := by
  simp [test] at * <;> grind

theorem boundary (t g e : Nat) (h : test «rabbi-yehudah-b-ilai» t g e) :
    t=500 ↔ e=1800000 := by
  simp [test] at * <;> grind

end Talmud.EdenRatioChain
