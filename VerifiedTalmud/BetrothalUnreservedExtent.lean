import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 43a:15. Rabbah bar Rav Huna distinguishes withholding part of an available interest from taking all that is available.
MODEL: Measure extent abstractly with positive free capacity at most the total. A nominal half interest is tested against this capacity, not the whole alone.
-/
namespace Talmud.BetrothalUnreservedExtent
open Catalog

def test (v : Person) (c t x : Nat) := v=«rabbah-b-rav-huna» ∧ (0<c ∧ c≤t ∧ x=c)

theorem criterion (c t : Nat) (q : 0<t) :
    test «rabbah-b-rav-huna» c (2*t) t ↔ c=t := by
  simp [test] at * <;> grind

theorem boundary (c t x d : Nat) (q : test «rabbah-b-rav-huna» c t x) (h : c+d≤t) :
    ¬test «rabbah-b-rav-huna» (c+d) t x ↔ 0<d := by
  simp [test] at * <;> grind

end Talmud.BetrothalUnreservedExtent
