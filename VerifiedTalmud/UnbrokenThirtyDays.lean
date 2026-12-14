import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 10a:18. Abaye cites a reading that the thirty days form a continuous block.
MODEL: Split exactly thirty counted days into two nonempty consecutive runs with a nonnegative intervening gap. Only the duration inference of the baraita is represented.
-/
namespace Talmud.UnbrokenThirtyDays
open Catalog

def test (v : Person) (a b g : Nat) := v=«abaye» ∧ (0<a ∧ 0<b ∧ a+b=30 ∧ a+g+b≤30)

theorem criterion (a b g : Nat) (h : 0<a) (q : 0<b) (k : a+b=30) :
    test «abaye» a b g ↔ g=0 := by
  simp [test] at * <;> grind

theorem boundary (a b g c : Nat) (h : test «abaye» a b g) (k : 0<c) :
    test «abaye» (a+c) (b-c) g ↔ c<b := by
  simp [test] at * <;> grind

end Talmud.UnbrokenThirtyDays
