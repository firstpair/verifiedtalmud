import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:1. The Mishnah distinguishes planting or keeping mixtures from use of their produce.
MODEL: Restrict to vineyard and seed mixtures, using flags for vineyard, sowing or retaining, and benefiting. Do not infer rules about wearing or breeding.
-/
namespace Talmud.VineyardUseProfiles
open Catalog

def test (g s b : Prop) := ¬s ∧ ¬(g ∧ b)

theorem criterion (s b : Prop) :
    test False s b ∧ ¬test True s b ↔ ¬s ∧ b := by
  simp [test] at * <;> grind

theorem boundary (g s b : Prop) :
    (test g s b ∨ test g s (¬b)) ∧ ¬(test g s b ∧ test g s (¬b)) ↔ ¬s ∧ g := by
  simp [test] at * <;> grind

end Talmud.VineyardUseProfiles
