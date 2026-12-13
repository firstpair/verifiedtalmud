import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 87a:14. The Mishnah evaluates a wine mixture as though the wine were water.
MODEL: Represent visibility in water by an unspecified maximum dilution for a fixed amount of the relevant blood. This monotone cutoff is a modeling assumption, not a ratio supplied by the Mishnah.
-/
namespace Talmud.AppearanceWaterSubstitution
open Catalog

def test (b a t : Nat) := b+a≤t

theorem criterion (b a t : Nat) :
    test b a t ↔ test a b t ∧ b≤t := by
  simp [test] at * <;> grind

theorem boundary (b a t k : Nat) (h : test b a t) :
    test b (a+k) t ↔ k≤t-(b+a) := by
  simp [test] at * <;> grind

end Talmud.AppearanceWaterSubstitution
