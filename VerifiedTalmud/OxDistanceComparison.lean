import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 33a:6. Rav Hoshaya contrasts fifty cubits with the full range of vision.
MODEL: Compare stated distances as formal thresholds parametrizing visible range in cubits. No practical safety standard inferred.
-/
namespace Talmud.OxDistanceComparison
open Catalog

def test (v : Person) (m : Prop) (d x : Nat) := v=«rav-hoshaya» ∧ ((m ∧ x≤d ∨ ¬m ∧ 50≤d))

theorem criterion (d x : Nat) :
    test «rav-hoshaya» False d x ∧ ¬test «rav-hoshaya» True d x ↔ 50≤d ∧ d<x := by
  simp [test] at * <;> grind

theorem boundary (d x : Nat) :
    test «rav-hoshaya» False d x ∧ test «rav-hoshaya» True d x ↔ max 50 x≤d := by
  simp [test] at * <;> grind

end Talmud.OxDistanceComparison
