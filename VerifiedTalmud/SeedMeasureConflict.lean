import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:1:9. Two measures for two qab are juxtaposed before differing reports in Rav Huna’s name.
MODEL: Compare only the anonymous motivating measures. Use ninety-sixths of a qab and a weak threshold convention for a quarter versus one twenty-fourth of two. No assignment of nine or eight to individual transmitters.
-/
namespace Talmud.SeedMeasureConflict
open Catalog

def test (b : Prop) (x : Nat) := b ∧ 4*x≥96 ∨ ¬b ∧ 24*x≥192

theorem criterion (x : Nat) :
    test False x ∧ ¬test True x ↔ 8≤x ∧ x<24 := by
  simp [test] at * <;> omega

theorem boundary (x : Nat) :
    test False x ↔ test True (3*x) := by
  simp [test] at * <;> omega

end Talmud.SeedMeasureConflict
