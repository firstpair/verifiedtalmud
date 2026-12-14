import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 50b:9. Two citations contrast oil on the pruned tree with treatments of unripe figs restricted to before the new year.
MODEL: Model the apparent contradiction as a challenge to an undifferentiated permission for all oil use, not as a ruling on unmentioned cases.
-/
namespace Talmud.SeventhYearOilPuzzle
open Catalog

def test (p f u : Prop) := (u → (p ↔ f)) ∧ p

theorem criterion (p f u : Prop) (h : test p f u) (q : ¬f) :
    ¬u ∧ test p f False := by
  simp [test] at * <;> grind

theorem boundary (p f u : Prop) (h : test p f u) :
    test p (¬f) u ↔ ¬u := by
  simp [test] at * <;> grind

end Talmud.SeventhYearOilPuzzle
