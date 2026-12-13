import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 56a:5. Rabbi Yose locates north and south by the two solstice pairs and the midpoint by the equinox.
MODEL: Idealize one side by an integral axis increasing northward, with the equinox at its midpoint. No astronomical accuracy is inferred.
-/
namespace Talmud.SeasonalSquaringAxis
open Catalog

def test (v : Person) (s e n : Nat) := v=«rabbi-yose-b-chalafta» ∧ (s<n ∧ s+n=2*e)

theorem criterion (s e n : Nat) (h : test «rabbi-yose-b-chalafta» s e n) :
    s<e ∧ e<n ∧ e-s=n-e := by
  simp [test] at * <;> grind

theorem boundary (s e n f : Nat) (h : test «rabbi-yose-b-chalafta» s e n) :
    test «rabbi-yose-b-chalafta» s f n ↔ f=e := by
  simp [test] at * <;> grind

end Talmud.SeasonalSquaringAxis
