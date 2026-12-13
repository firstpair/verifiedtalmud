import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 3a:25-27. The baraita contrasts one collective offering with separate offerings according to the object of ignorance.
MODEL: Assume one lapse and n distinct labor categories among the thirty-nine. Use u for unawareness of categories rather than of Shabbat and count offerings k only.
-/
namespace Talmud.SabbathIgnoranceGrouping
open Catalog

def test (u : Prop) (n k : Nat) := 0<n ∧ n≤39 ∧ ((u ∧ k=n) ∨ (¬u ∧ k=1))

theorem criterion (n k : Nat) :
    test True n k ∧ test False n k ↔ n=1 ∧ k=1 := by
  simp [test] at * <;> grind

theorem boundary (n x y : Nat) (h : test True n x) (q : test False n y) :
    x-y≤38 ∧ (x-y=38 ↔ n=39) := by
  simp [test] at * <;> omega

end Talmud.SabbathIgnoranceGrouping
