import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:1:22. Rabbi put eleven nails on one shoe and thirteen on the other. Zeira permits all on one.
MODEL: Compare the reported allocation with full concentration while preserving the count of twenty-four. Orientation is arbitrary.
-/
namespace Talmud.WatchNailDistribution
open Catalog

def test (v : Person) (left right : Nat) := (v=«rabi» ∧ left=11 ∧ right=13) ∨ (v=«rav-zera» ∧ left+right=24 ∧ (left=0 ∨ right=0))

theorem criterion (l r k : Nat) (h : test «rabi» l r) :
    test «rav-zera» (l-k) (r+k) ↔ k=11 := by
  simp [test,«rabi»,«rav-zera»] at * <;> grind

theorem boundary (l r k : Nat) (h : test «rabi» l r) :
    l+k=r-k ↔ k=1 := by
  simp [test,«rabi»,«rav-zera»] at * <;> grind

end Talmud.WatchNailDistribution
