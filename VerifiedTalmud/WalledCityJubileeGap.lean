import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 31b:17. Rav Safra explains the additional Jubilee exclusion for a walled house during its first year.
MODEL: Model the interval where a proposed release would add something before final vesting. Take a common clock for sale, Jubilee and deadline.
-/
namespace Talmud.WalledCityJubileeGap
open Catalog

def test (v : Person) (s j d : Nat) := v=«rav-safra» ∧ (s≤j ∧ j<d)

theorem criterion (s j d : Nat) (q : s<d) :
    test «rav-safra» s j d ↔ s≤j ∧ j-s<d-s := by
  simp [test] at * <;> grind

theorem boundary (s j d x : Nat) (q : test «rav-safra» s j d) :
    ¬test «rav-safra» s (j+x) d ↔ d-j≤x := by
  simp [test] at * <;> grind

end Talmud.WalledCityJubileeGap
